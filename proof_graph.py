#!/usr/bin/env python3
"""Build and replay portable graphs of Lean statements and proof witnesses."""

import argparse
from collections import deque
import hashlib
import json
import os
from pathlib import Path
import re
import subprocess
import tempfile
from urllib.parse import urlsplit

from viewer import render_dot, render_html


ROOT = Path(__file__).resolve().parent
DEFAULT_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
MODULE_COMPONENT = r"(?:[^\W\d][\w'!?]*|«[^»/:@\\\x00-\x1f]+»)"
MODULE_NAME = re.compile(rf"{MODULE_COMPONENT}(?:\.{MODULE_COMPONENT})*")


def fields(value, location, required, optional=()):
    if not isinstance(value, dict):
        raise ValueError(f"{location} must be an object")
    missing = sorted(set(required) - value.keys())
    unknown = sorted(value.keys() - set(required) - set(optional))
    if missing or unknown:
        raise ValueError(f"{location} has missing fields {missing} and unknown fields {unknown}")


def text_field(record, key):
    value = record[key]
    if not isinstance(value, str) or not value.strip():
        raise ValueError(f"{key} must be a nonempty string")
    return value


def string_list(value, location):
    if not isinstance(value, list) or any(not isinstance(item, str) or not item.strip() for item in value):
        raise ValueError(f"{location} must be an array of nonempty strings")
    if len(value) != len(set(value)):
        raise ValueError(f"{location} contains duplicates")
    return value


def unique_object(pairs):
    result = {}
    for key, value in pairs:
        if key in result:
            raise ValueError(f"Duplicate JSON key {key!r}")
        result[key] = value
    return result


def validate_claim(claim, index):
    where = f"claims[{index}]"
    fields(claim, where, ("id", "title", "statement"), ("witness", "sources", "catalogue_ids"))
    if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", text_field(claim, "id")):
        raise ValueError(f"{where}.id must be a lowercase slug")
    text_field(claim, "title")
    text_field(claim, "statement")
    if claim.get("witness") is not None:
        text_field(claim, "witness")
    ids = string_list(claim.get("catalogue_ids", []), f"{where}.catalogue_ids")
    if any(not re.fullmatch(r"[A-Z][0-9]{6,}", catalogue_id) for catalogue_id in ids):
        raise ValueError(f"{where}.catalogue_ids must use Open TANUKI catalogue IDs")
    sources = claim.get("sources", [])
    if not isinstance(sources, list):
        raise ValueError(f"{where}.sources must be an array")
    for source in sources:
        fields(source, f"{where}.sources entry", ("label",), ("url",))
        text_field(source, "label")
        if "url" in source:
            url = urlsplit(text_field(source, "url"))
            if url.scheme not in {"https", "http"} or not url.hostname:
                raise ValueError(f"{where}.sources URLs must use HTTP or HTTPS")


def load_manifest(path):
    raw = path.read_bytes()
    config = json.loads(raw, object_pairs_hook=unique_object)
    fields(config, "manifest", ("schema_version", "title", "lean", "claims"))
    if type(config["schema_version"]) is not int or config["schema_version"] != 1:
        raise ValueError("schema_version must be 1")
    text_field(config, "title")
    lean = config["lean"]
    fields(lean, "lean", ("modules",), ("project", "allowed_axioms"))
    modules = string_list(lean["modules"], "lean.modules")
    if not modules or any(not MODULE_NAME.fullmatch(module) for module in modules):
        raise ValueError("lean.modules must list one or more Lean module names")
    if "project" in lean:
        text_field(lean, "project")
    string_list(lean.get("allowed_axioms", DEFAULT_AXIOMS), "lean.allowed_axioms")

    claims = config["claims"]
    if not isinstance(claims, list) or not claims:
        raise ValueError("claims must list at least one claim")
    for index, claim in enumerate(claims):
        validate_claim(claim, index)
    for key in ("id", "statement", "witness"):
        names = [claim[key] for claim in claims if claim.get(key) is not None]
        if len(set(names)) != len(names):
            raise ValueError(f"Each claim must have a unique {key}")
    return config, hashlib.sha256(raw).hexdigest()


def compile_lean(config, project, lake):
    modules = config["lean"]["modules"]
    claims = [dict(id=c["id"], statement=c["statement"], witness=c.get("witness")) for c in config["claims"]]
    imports = "\n".join(f"import {module}" for module in modules)
    lean_source = (ROOT / "lean/Export.lean").read_text(encoding="utf-8")
    subprocess.run([lake, "build", *[f"+{module}" for module in modules]], cwd=project, check=True)
    with tempfile.TemporaryDirectory(prefix="proof-graph-") as temporary:
        directory = Path(temporary)
        exporter = directory / "Export.lean"
        exporter.write_text(lean_source.replace("-- PROJECT_IMPORTS", imports), encoding="utf-8")
        (directory / "input.json").write_text(json.dumps(dict(modules=modules, claims=claims)), encoding="utf-8")
        env = dict(os.environ, PROOF_GRAPH_EXPORT_DIR=str(directory))
        subprocess.run([lake, "env", "lean", str(exporter)], cwd=project, env=env, check=True)
        return json.loads((directory / "compiled.json").read_text(encoding="utf-8"))


def proof_edges(nodes, references):
    """Find the shortest compiled path to each nearest displayed witness."""
    by_witness = {node["witness"]: node["id"] for node in nodes if node["witness"]}
    edges = []
    evidence = set()
    for witness, target in by_witness.items():
        parents = {witness: None}
        queue = deque((name, witness) for name in references[witness]["value_references"])
        while queue:
            name, parent = queue.popleft()
            if name in parents:
                continue
            parents[name] = parent
            if name in by_witness:
                path = [name]
                while parents[path[-1]] is not None:
                    path.append(parents[path[-1]])
                path.reverse()
                evidence.update(path[:-1])
                edges.append(dict(source=by_witness[name], target=target, kind="proof", path=path))
                continue
            refs = references[name]
            neighbors = sorted(set(refs["value_references"]) | set(refs["type_references"]))
            queue.extend((neighbor, name) for neighbor in neighbors if neighbor not in parents)
    return edges, {name: references[name] for name in sorted(evidence)}


def make_graph(config, manifest_hash, compiled):
    allowed = set(config["lean"].get("allowed_axioms", DEFAULT_AXIOMS)) - {"sorryAx"}
    metadata = {record["id"]: record for record in compiled["claims"]}
    by_statement = {record["statement"]: record["id"] for record in metadata.values()}
    if len(by_statement) != len(metadata):
        raise ValueError("Each claim must name a different compiled statement")
    witnesses = [record["witness"] for record in metadata.values() if record["witness"]]
    if len(witnesses) != len(set(witnesses)):
        raise ValueError("Each witness must belong to one claim")
    nodes = []
    premises = []
    for claim in config["claims"]:
        claim_id = claim["id"]
        record = metadata[claim_id]
        axioms = sorted(set(record["axioms"]))
        unexpected = sorted(set(axioms) - allowed)
        if unexpected:
            raise ValueError(f"{claim_id} uses disallowed axioms {', '.join(unexpected)}")

        refs = sorted((set(record["premise_references"]) & by_statement.keys()) - {record["statement"]})
        status = "open"
        if record["witness"]:
            status = "conditional" if refs else "proved"
        for name in refs:
            premises.append(dict(source=by_statement[name], target=claim_id, kind="premise"))

        node = {**claim, **record, "status": status}
        node["axioms"] = axioms
        node["premise_references"] = refs
        nodes.append(node)

    references = {
        record["name"]: {
            kind: sorted(set(record[kind])) for kind in ("value_references", "type_references")
        }
        for record in compiled["declarations"]
    }
    edges, evidence = proof_edges(nodes, references)
    return {
        "schema_version": 1,
        "title": config["title"],
        "build": {
            "lean_version": compiled["lean_version"],
            "manifest_sha256": manifest_hash,
            "modules": config["lean"]["modules"],
            "allowed_axioms": sorted(allowed),
        },
        "nodes": nodes,
        "edges": sorted(edges + premises, key=lambda edge: (edge["source"], edge["target"], edge["kind"])),
        "reference_evidence": evidence,
    }


def artifacts(graph):
    dot = render_dot(graph)
    svg = subprocess.run(["dot", "-Tsvg"], input=dot, encoding="utf-8", stdout=subprocess.PIPE, check=True).stdout
    return {
        "dependency_graph.json": json.dumps(graph, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        "dependency_graph.dot": dot,
        "dependency_graph.svg": svg,
        "dependency_graph.html": render_html(graph, svg),
    }


def save(output, files, check):
    if check:
        changed = []
        for name, contents in files.items():
            path = output / name
            if not path.is_file() or path.read_bytes() != contents.encode("utf-8"):
                changed.append(name)
        if changed:
            raise ValueError(f"Missing or stale artifacts in {output} ({', '.join(changed)})")
        return

    output.mkdir(parents=True, exist_ok=True)
    for name in files:
        if (output / name).is_dir():
            raise IsADirectoryError(f"Expected an artifact file at {output / name}")
    with tempfile.TemporaryDirectory(prefix=".proof-graph-", dir=output) as temporary:
        staging = Path(temporary)
        for name, contents in files.items():
            (staging / name).write_bytes(contents.encode("utf-8"))
        for name in files:
            (staging / name).replace(output / name)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="JSON manifest listing Lean modules and claims")
    parser.add_argument("--output", type=Path, default=Path("build/proof-graph"), help="artifact directory")
    parser.add_argument("--check", action="store_true", help="replay the build and compare existing artifacts")
    parser.add_argument("--lake", default="lake", help="Lake executable, if unavailable on PATH")
    args = parser.parse_args()
    try:
        manifest = args.manifest.resolve()
        config, manifest_hash = load_manifest(manifest)
        project = (manifest.parent / config["lean"].get("project", ".")).resolve()
        lake = str(Path(args.lake).resolve()) if os.path.dirname(args.lake) else args.lake
        compiled = compile_lean(config, project, lake)
        graph = make_graph(config, manifest_hash, compiled)
        save(args.output, artifacts(graph), args.check)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"proof-graph: {error}\n")
    action = "Verified" if args.check else "Built"
    print(f"{action} {len(graph['nodes'])} claims and {len(graph['edges'])} edges in {args.output}")


if __name__ == "__main__":
    main()
