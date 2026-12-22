"""Tests for manifest checks, status, fingerprints, certificates, and Lean exports."""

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

# bounds on the Lean builds of the example, which need far less than this
LIMITS = proof_graph.Limits(jobs=2, memory_gib=16)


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


def node(node_id, kind="witness", premises=()):
    return {"id": node_id, "witness": f"w.{node_id}" if kind == "witness" else None,
            "certificate": {} if kind == "certificate" else None, "premises": list(premises)}


class ManifestTests(unittest.TestCase):
    def test_catalogue_links_use_catalogue_identifiers(self):
        base = {"id": "a", "title": "A", "statement": "Test.A"}
        load(manifest(nodes=[{**base, "catalogue": ["R000001", "M000001", "MOD000001", "A1000000"]}]))
        for record in ("R0000001", "X000001", "R1", "MODX00001"):
            with self.assertRaisesRegex(ValueError, "catalogue identifiers"):
                load(manifest(nodes=[{**base, "catalogue": [record]}]))

    def test_certificates_replace_witnesses(self):
        certificate = {"formula": "Test.f", "dimacs": "f.cnf", "format": "lrat"}
        base = {"id": "a", "title": "A", "statement": "Test.A"}
        load(manifest(nodes=[{**base, "certificate": certificate}]))
        with self.assertRaisesRegex(ValueError, "both a witness and a certificate"):
            load(manifest(nodes=[{**base, "witness": "Test.a", "certificate": certificate}]))
        with self.assertRaisesRegex(ValueError, "format"):
            load(manifest(nodes=[{**base, "certificate": {**certificate, "format": "LRAT proof"}}]))

    def test_untested_lean_versions_are_rejected(self):
        with self.assertRaisesRegex(ValueError, "not been tested"):
            proof_graph.select_exporter("3.0.0")


class StatusTests(unittest.TestCase):
    def test_open_premises_propagate_through_proved_implications(self):
        nodes = [node("a", kind="open"), node("b", premises=["a"]), node("c", premises=["b"])]
        self.assertEqual(proof_graph.rests_on(nodes), {"b": (["a"], []), "c": (["a"], [])})
        nodes[0]["witness"] = "w.a"
        self.assertEqual(proof_graph.rests_on(nodes), {"a": ([], []), "b": ([], []), "c": ([], [])})

    def test_certificates_propagate_like_premises(self):
        nodes = [node("sat", kind="certificate"), node("open", kind="open"),
                 node("b", premises=["sat"]), node("c", premises=["b", "open"])]
        self.assertEqual(proof_graph.rests_on(nodes), {"b": ([], ["sat"]), "c": (["open"], ["sat"])})

    def test_witnessed_nodes_cannot_assume_each_other(self):
        with self.assertRaisesRegex(ValueError, "cycle"):
            proof_graph.rests_on([node("a", premises=["b"]), node("b", premises=["a"])])

    def test_assumed_propositions_must_be_nodes_or_listed_hypotheses(self):
        statements = {"Test.A": "a"}
        record = {"hypothesis_propositions": ["Test.A", "Test.P"]}
        proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P"]}, record, statements)
        with self.assertRaisesRegex(ValueError, "no statement node states"):
            proof_graph.check_hypotheses({"id": "b"}, record, statements)
        with self.assertRaisesRegex(ValueError, "does not assume"):
            proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P", "Test.Q"]}, record, statements)
        with self.assertRaisesRegex(ValueError, "node statements"):
            proof_graph.check_hypotheses({"id": "b", "hypotheses": ["Test.P", "Test.A"]}, record, statements)


class DimacsTests(unittest.TestCase):
    def test_comments_and_line_breaks_do_not_matter(self):
        text = "c example\np cnf 3 2\n1 -2\n0 2 3 0\n"
        self.assertEqual(proof_graph.parse_dimacs(text, "f"), (3, [(1, -2), (2, 3)]))

    def test_malformed_files_are_rejected(self):
        for text, message in (("1 2 0\n", "before its problem line"), ("p cnf 2 1\n1 3 0\n", "beyond"),
                              ("p cnf 2 2\n1 2 0\n", "declares 2 clauses"), ("p cnf 2 1\n1 2\n", "inside a clause")):
            with self.assertRaisesRegex(ValueError, message):
                proof_graph.parse_dimacs(text, "f")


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

    def build(self, prebuilt=None):
        graph = proof_graph.build_graph(self.manifest, prebuilt=prebuilt, limits=LIMITS)
        return graph, {item["id"]: item for item in graph["nodes"]}

    def edit(self, path, old, new):
        path = self.project / path
        text = path.read_text(encoding="utf-8")
        self.assertIn(old, text)
        path.write_text(text.replace(old, new, 1), encoding="utf-8")

    def edit_manifest(self, change):
        config = json.loads(self.manifest.read_text(encoding="utf-8"))
        change(config)
        self.manifest.write_text(json.dumps(config), encoding="utf-8")

    def node_spec(self, config, node_id):
        return next(node for node in config["nodes"] if node["id"] == node_id)

    def git(self, directory, *args):
        command = ["git", "-C", str(directory), "-c", "user.name=test", "-c", "user.email=test@example.com", *args]
        return subprocess.run(command, check=True, capture_output=True, text=True).stdout.strip()

    def test_example_statuses_and_premises(self):
        graph, nodes = self.build()
        self.assertEqual({key: value["status"] for key, value in nodes.items()}, {
            "left-zero": "proved", "right-zero": "proved", "zero-products": "proved", "zero-commutes": "proved",
            "left-absorbing": "proved", "associative": "open", "reassociate-four": "conditional"})
        self.assertEqual(nodes["reassociate-four"]["open_premises"], ["associative"])
        self.assertEqual(sorted(graph["build"]["sources"]),
                         ["QuaternionExample.Proofs", "QuaternionExample.Specs", "QuaternionExample.Zero"])

    def test_definition_changes_change_fingerprints(self):
        _, before = self.build()
        self.edit("QuaternionExample/Specs.lean", "/-- A quaternion is zero", "/-- A quaternion is null")
        _, comment = self.build()
        self.edit("QuaternionExample/Specs.lean", "⟨x.re * y.re - x.i * y.i", "⟨x.re * y.re + x.i * y.i")
        _, changed = self.build()
        for node_id in before:
            self.assertEqual(before[node_id]["statement_sha256"], comment[node_id]["statement_sha256"])
            self.assertNotEqual(before[node_id]["statement_sha256"], changed[node_id]["statement_sha256"])

    def test_negated_statements_are_not_premises(self):
        self.edit("QuaternionExample/Specs.lean", "end Statements",
                  "abbrev NotAssociative : Prop := ¬ Associative\n\nend Statements")
        self.edit_manifest(lambda config: config["nodes"].append({
            "id": "not-associative", "title": "Nonassociativity",
            "statement": "QuaternionExample.Statements.NotAssociative"}))
        _, nodes = self.build()
        self.assertEqual(nodes["not-associative"]["premises"], [])

    def test_unlisted_hypotheses_are_rejected(self):
        self.edit_manifest(lambda config: self.node_spec(config, "left-absorbing").pop("hypotheses"))
        with self.assertRaisesRegex(ValueError, "QuaternionExample.IsZero"):
            self.build()

    def test_declarations_are_the_review_set_and_lemmas_are_cited_statements(self):
        graph, nodes = self.build()
        entries, lemmas = graph["declarations"], graph["lemmas"]
        self.assertIn("def mul (x y : Quaternion) : Quaternion :=", entries["QuaternionExample.mul"]["source"])
        self.assertEqual(nodes["left-absorbing"]["review_declarations"], [
            "QuaternionExample.IsZero", "QuaternionExample.Quaternion", "QuaternionExample.Statements.LeftAbsorbing",
            "QuaternionExample.mul", "QuaternionExample.zero"])
        self.assertEqual(set(entries), set().union(*(node["review_declarations"] for node in nodes.values())))
        lemma = "_private.QuaternionExample.Proofs.0.QuaternionExample.Proofs.combine_zero_products"
        self.assertEqual(nodes["zero-products"]["lemmas"], [lemma])
        self.assertEqual(lemmas[lemma]["source"],
                         "private theorem combine_zero_products (x : Quaternion) :\n"
                         "    mul zero x = zero ∧ mul x zero = zero")
        self.assertEqual(lemmas[lemma]["display_name"], "QuaternionExample.Proofs.combine_zero_products")

    def test_theorems_serve_as_their_own_statements(self):
        graph, nodes = self.build()
        node = nodes["zero-commutes"]
        self.assertEqual(node["witness"], node["statement"])
        self.assertEqual(node["lemmas"], ["QuaternionExample.Proofs.left_zero", "QuaternionExample.Proofs.right_zero"])
        self.assertTrue(graph["declarations"][node["statement_declaration"]]["source"].endswith(
            "theorem zero_commutes (x : Quaternion) : mul zero x = mul x zero"))
        self.edit_manifest(lambda config: self.node_spec(config, "zero-commutes").update(
            witness="QuaternionExample.Proofs.other"))
        with self.assertRaises(subprocess.CalledProcessError):
            self.build()

    def test_prebuilt_modules_give_the_same_graph(self):
        built, _ = self.build()
        prebuilt = self.directory / "prebuilt"
        shutil.copytree(self.project / ".lake/build/lib/lean", prebuilt)
        shutil.rmtree(self.project / ".lake/build")
        graph, _ = self.build(prebuilt=prebuilt)
        self.assertFalse((self.project / ".lake/build/lib/lean/QuaternionExample").exists())
        self.assertTrue(graph["build"].pop("prebuilt"))
        self.assertFalse(built["build"].pop("prebuilt"))
        self.assertEqual(graph, built)

    def test_repository_links_require_matching_sources(self):
        self.git(self.project, "init", "-q")
        self.git(self.project, "add", ".")
        self.git(self.project, "commit", "-q", "-m", "example")
        rev = self.git(self.project, "rev-parse", "HEAD")
        self.edit_manifest(lambda config: config["lean"].update(
            repository={"url": "https://github.com/opentanuki/example.git", "rev": rev}))
        self.git(self.project, "commit", "-q", "-am", "manifest")
        graph, _ = self.build()
        self.assertEqual(graph["declarations"]["QuaternionExample.mul"]["url"],
                         f"https://github.com/opentanuki/example/blob/{rev}/QuaternionExample/Specs.lean#L16")
        self.edit("QuaternionExample/Specs.lean", "/-- A quaternion is zero", "/-- A quaternion is null")
        with self.assertRaisesRegex(ValueError, "differ from revision"):
            self.build()

    def test_review_packages_show_their_definitions(self):
        dependency = self.directory / "dependency"
        dependency.mkdir()
        shutil.copy(self.project / "lean-toolchain", dependency)
        (dependency / "lakefile.toml").write_text('name = "dep"\n\n[[lean_lib]]\nname = "Dep"\n', encoding="utf-8")
        (dependency / "Dep.lean").write_text("/-- Twice `n`. -/\ndef double (n : Nat) : Nat := 2 * n\n",
                                            encoding="utf-8")
        self.git(dependency, "init", "-q")
        self.git(dependency, "add", ".")
        self.git(dependency, "commit", "-q", "-m", "dependency")
        rev = self.git(dependency, "rev-parse", "HEAD")
        wrapper = self.directory / "wrapper"
        wrapper.mkdir()
        shutil.copy(self.project / "lean-toolchain", wrapper)
        (wrapper / "lakefile.toml").write_text(
            f'name = "wrapper"\n\n[[require]]\nname = "dep"\ngit = "{dependency}"\nrev = "{rev}"\n\n'
            '[[lean_lib]]\nname = "Wrapper"\n', encoding="utf-8")
        (wrapper / "Wrapper.lean").write_text(
            "import Dep\n\ntheorem double_two : double 2 = 4 := rfl\n", encoding="utf-8")
        subprocess.run(["lake", "update"], cwd=wrapper, check=True, capture_output=True)
        self.manifest = wrapper / "proof-graph.json"
        config = {"schema_version": 1, "title": "Wrapper", "lean": {"modules": ["Wrapper"]},
                  "nodes": [{"id": "double-two", "title": "Twice two", "statement": "double_two"}]}
        self.manifest.write_text(json.dumps(config), encoding="utf-8")
        graph, nodes = self.build()
        self.assertEqual(nodes["double-two"]["review_declarations"], ["double_two"])
        self.assertIn({"name": "double", "origin": "package:dep"}, graph["declarations"]["double_two"]["external"])
        config["lean"]["review_packages"] = ["dep"]
        self.manifest.write_text(json.dumps(config), encoding="utf-8")
        graph, nodes = self.build()
        self.assertEqual(nodes["double-two"]["review_declarations"], ["double", "double_two"])
        self.assertIn("def double (n : Nat) : Nat := 2 * n", graph["declarations"]["double"]["source"])
        self.assertIn("Dep", graph["build"]["sources"])
        self.assertTrue(graph["build"]["packages"][0]["review"])

    def test_certificates_match_their_formulas(self):
        self.manifest = self.project / "pigeonhole.json"
        _, nodes = self.build()
        self.assertEqual(nodes["pigeonhole-unsat"]["status"], "certified")
        self.assertEqual(nodes["no-injection"]["status"], "certified")
        self.assertEqual(nodes["no-injection"]["certificates"], ["pigeonhole-unsat"])
        self.assertIn("PigeonholeExample.seat", nodes["no-injection"]["review_declarations"])
        self.assertNotIn("PigeonholeExample.Proofs.assignment", nodes["no-injection"]["review_declarations"])
        self.edit("sat/pigeonhole.cnf", "-2 -4 0", "-2 -3 0")
        with self.assertRaisesRegex(ValueError, "clause 7"):
            self.build()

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
