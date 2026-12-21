"""Tests for manifest checks, claim status, fingerprints, and Lean exports."""

import json
from pathlib import Path
import re
import shutil
import subprocess
import sys
import tempfile
import unittest

ROOT = Path(__file__).resolve().parent.parent
sys.path.insert(0, str(ROOT))

import proof_graph  # noqa: E402


def manifest(**overrides):
    config = {
        "schema_version": 1,
        "title": "Test",
        "lean": {"modules": ["Test.Specs"]},
        "nodes": [{"id": "a", "title": "A", "statement": "Test.A", "witness": "Test.a"}],
    }
    config.update(overrides)
    return config


def load(config):
    with tempfile.TemporaryDirectory() as directory:
        path = Path(directory) / "proof-graph.json"
        path.write_text(json.dumps(config), encoding="utf-8")
        return proof_graph.load_manifest(path)[0]


def node(claim_id, witness=True, premises=()):
    return {"id": claim_id, "witness": f"w.{claim_id}" if witness else None, "premises": list(premises)}


class ManifestTests(unittest.TestCase):
    def test_catalogue_links_use_verification_target_ids(self):
        claim = {"id": "a", "title": "A", "statement": "Test.A", "witness": "Test.a"}
        for target in ({"result": "R000001"}, {"algorithm": "A1000000"}, {"circuit": "C000002"}):
            load(manifest(verification="V000001", nodes=[{**claim, "catalogue": [target]}]))
        for target in ({"result": "R0000001"}, {"map": "M000001"}, {"result": "R1"},
                       {"result": "R000001", "circuit": "C000001"}):
            with self.assertRaises(ValueError):
                load(manifest(verification="V000001", nodes=[{**claim, "catalogue": [target]}]))

    def test_catalogue_links_need_a_verification_and_a_witness(self):
        claim = {"id": "a", "title": "A", "statement": "Test.A", "catalogue": [{"result": "R000001"}]}
        with self.assertRaisesRegex(ValueError, "verification"):
            load(manifest(nodes=[{**claim, "witness": "Test.a"}]))
        with self.assertRaisesRegex(ValueError, "no witness"):
            load(manifest(verification="V000001", nodes=[claim]))
        with self.assertRaisesRegex(ValueError, "verification ID"):
            load(manifest(verification="P000001"))

    def test_a_catalogue_record_belongs_to_one_claim(self):
        claims = [{"id": name, "title": name, "statement": f"Test.{name}", "witness": f"Test.w{name}",
                   "catalogue": [{"result": "R000001"}]} for name in ("a", "b")]
        with self.assertRaisesRegex(ValueError, "one statement node"):
            load(manifest(verification="V000001", nodes=claims))

    def test_untested_lean_versions_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "not been tested"):
            proof_graph.select_exporter("3.0.0")


class StatusTests(unittest.TestCase):
    def test_open_premises_propagate_through_proved_implications(self):
        nodes = [node("a", witness=False), node("b", premises=["a"]), node("c", premises=["b"])]
        self.assertEqual(proof_graph.open_premises(nodes), {"b": ["a"], "c": ["a"]})
        nodes[0]["witness"] = "w.a"
        self.assertEqual(proof_graph.open_premises(nodes), {"a": [], "b": [], "c": []})

    def test_witnessed_claims_cannot_assume_each_other(self):
        with self.assertRaisesRegex(ValueError, "cycle"):
            proof_graph.open_premises([node("a", premises=["b"]), node("b", premises=["a"])])

    def test_assumed_propositions_must_be_claims_or_listed_hypotheses(self):
        statements = {"Test.A": "a"}
        record = {"hypothesis_propositions": ["Test.A", "Test.P"]}
        proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P"]}, record, statements)
        with self.assertRaisesRegex(ValueError, "no statement node states"):
            proof_graph.check_hypotheses({"id": "b"}, record, statements)
        with self.assertRaisesRegex(ValueError, "does not assume"):
            proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P", "Test.Q"]}, record, statements)
        with self.assertRaisesRegex(ValueError, "node statements"):
            proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P", "Test.A"]}, record, statements)


class FingerprintTests(unittest.TestCase):
    def constants(self, content_c="c", pin="rev1"):
        return [
            {"name": "a", "content": "a", "references": ["b", "ext"]},
            {"name": "b", "content": "b", "references": ["a", "c"]},
            {"name": "c", "content": content_c, "references": []},
            {"name": "d", "content": "d", "references": []},
            {"name": "ext", "origin": "package:dep"},
        ], {"package:dep": pin}

    def test_components_follow_their_dependencies(self):
        graph = {"a": ["b"], "b": ["a", "c"], "c": [], "d": []}
        order = proof_graph.components(graph)
        self.assertEqual(sorted(map(tuple, order)), [("a", "b"), ("c",), ("d",)])
        self.assertLess(order.index(["c"]), order.index(["a", "b"]))

    def test_fingerprints_cover_dependencies_and_pins(self):
        base = proof_graph.fingerprints(*self.constants())
        changed = proof_graph.fingerprints(*self.constants(content_c="c2"))
        repinned = proof_graph.fingerprints(*self.constants(pin="rev2"))
        self.assertNotEqual(base["a"], base["b"])
        self.assertNotEqual(base["a"], changed["a"])
        self.assertEqual(base["d"], changed["d"])
        self.assertNotEqual(base["a"], repinned["a"])
        self.assertEqual(base["c"], repinned["c"])

    def test_every_reference_must_be_exported(self):
        constants, pins = self.constants()
        with self.assertRaisesRegex(ValueError, "omits"):
            proof_graph.fingerprints(constants[:-1], pins)


def installed_toolchains():
    if not shutil.which("elan"):
        return set()
    listing = subprocess.run(["elan", "toolchain", "list"], capture_output=True, text=True).stdout
    return set(re.findall(r"leanprover/lean4:v(\S+)", listing))


@unittest.skipUnless(shutil.which("lake") and shutil.which("dot"), "Lean and Graphviz are required")
class LeanTests(unittest.TestCase):
    """Build copies of the example project and inspect their graphs."""

    def setUp(self):
        self.directory = Path(tempfile.mkdtemp(prefix="proof-graph-test-"))
        self.addCleanup(shutil.rmtree, self.directory)
        self.project = self.directory / "example"
        shutil.copytree(ROOT / "example", self.project, ignore=shutil.ignore_patterns(".lake"))
        self.manifest = self.project / "proof-graph.json"

    def build(self):
        result = {}
        graph = proof_graph.build_graph(self.manifest)
        for item in graph["nodes"]:
            result[item["id"]] = item
        return graph, result

    def edit(self, path, old, new):
        path = self.project / path
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding="utf-8")

    def edit_manifest(self, change):
        config = json.loads(self.manifest.read_text(encoding="utf-8"))
        change(config)
        self.manifest.write_text(json.dumps(config), encoding="utf-8")

    def test_example_statuses_and_premises(self):
        graph, nodes = self.build()
        self.assertEqual({key: value["status"] for key, value in nodes.items()}, {
            "left-zero": "proved", "right-zero": "proved", "zero-products": "proved",
            "left-absorbing": "proved", "associative": "open", "reassociate-four": "conditional"})
        self.assertEqual(nodes["reassociate-four"]["open_premises"], ["associative"])
        self.assertEqual(sorted(graph["build"]["sources"]),
                         ["QuaternionExample.Proofs", "QuaternionExample.Specs", "QuaternionExample.Zero"])

    def test_definition_changes_change_fingerprints(self):
        _, before = self.build()
        self.edit("QuaternionExample/Specs.lean", "/-- A quaternion is zero", "/-- A quaternion is null")
        graph, comment = self.build()
        self.edit("QuaternionExample/Specs.lean", "⟨x.re * y.re - x.i * y.i", "⟨x.re * y.re + x.i * y.i")
        _, changed = self.build()
        for claim_id in before:
            self.assertEqual(before[claim_id]["statement_sha256"], comment[claim_id]["statement_sha256"])
            self.assertNotEqual(before[claim_id]["statement_sha256"], changed[claim_id]["statement_sha256"])

    def test_negated_claims_are_not_premises(self):
        self.edit("QuaternionExample/Specs.lean", "end Statements",
                  "abbrev NotAssociative : Prop := ¬ Associative\n\nend Statements")
        self.edit_manifest(lambda config: config["nodes"].append({
            "id": "not-associative", "title": "Nonassociativity",
            "statement": "QuaternionExample.Statements.NotAssociative"}))
        _, nodes = self.build()
        self.assertEqual(nodes["not-associative"]["premises"], [])

    def test_unlisted_hypotheses_are_rejected(self):
        self.edit_manifest(lambda config: config["nodes"][3].pop("hypotheses"))
        with self.assertRaisesRegex(ValueError, "QuaternionExample.IsZero"):
            self.build()

    def test_catalogue_section_matches_the_nodes(self):
        def link(config):
            config["verification"] = "V000001"
            config["nodes"][2]["catalogue"] = [{"result": "R000002"}]
            config["nodes"][5]["catalogue"] = [{"result": "R000001"}]
        self.edit_manifest(link)
        graph, nodes = self.build()
        targets = graph["catalogue"]["targets"]
        self.assertEqual([target["result"] for target in targets], ["R000001", "R000002"])
        self.assertEqual(targets[0]["status"], "conditional")
        self.assertEqual(targets[1]["statement_sha256"], nodes["zero-products"]["statement_sha256"])

    def test_every_tested_toolchain_that_is_installed(self):
        tested = json.loads((ROOT / "lean/versions.json").read_text(encoding="utf-8"))
        versions = sorted(set(tested) & installed_toolchains())
        if not versions:
            self.skipTest("No tested toolchain is installed")
        (self.project / "lake-manifest.json").unlink()
        for version in versions:
            with self.subTest(version=version):
                (self.project / "lean-toolchain").write_text(f"leanprover/lean4:v{version}\n", encoding="utf-8")
                shutil.rmtree(self.project / ".lake", ignore_errors=True)
                graph, nodes = self.build()
                self.assertEqual(graph["build"]["lean_version"], version)
                self.assertEqual(nodes["reassociate-four"]["status"], "conditional")


if __name__ == "__main__":
    unittest.main()
