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
TOOLCHAIN = re.compile(r"leanprover/lean4:v?(\S+)")
FINGERPRINT_SCHEME = "proof-graph statement v1"


def catalogue_pattern(prefix):
    return re.compile(rf"{prefix}(?:[0-9]{{6}}|[1-9][0-9]{{6,}})")


# catalogue record types that a verification can target, with their ID patterns
CATALOGUE_TARGETS = {kind: catalogue_pattern(prefix) for kind, prefix in
                     (("result", "R"), ("algorithm", "A"), ("circuit", "C"), ("implementation", "I"))}
VERIFICATION_ID = catalogue_pattern("V")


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


def sha256(data):
    return hashlib.sha256(data if isinstance(data, bytes) else data.encode("utf-8")).hexdigest()


def canonical(value):
    return json.dumps(value, ensure_ascii=False, separators=(",", ":"))


def catalogue_target(target, location):
    """Return the record type and ID of one catalogue link."""
    if not isinstance(target, dict) or len(target) != 1:
        raise ValueError(f"{location} must name exactly one catalogue record")
    (kind, record), = target.items()
    if kind not in CATALOGUE_TARGETS:
        raise ValueError(f"{location} must name a {', '.join(CATALOGUE_TARGETS)}")
    if not isinstance(record, str) or not CATALOGUE_TARGETS[kind].fullmatch(record):
        raise ValueError(f"{location} must give a valid {kind} ID")
    return kind, record


def validate_node(claim, index):
    where = f"nodes[{index}]"
    fields(claim, where, ("id", "title", "statement"), ("witness", "sources", "catalogue", "hypotheses"))
    if not re.fullmatch(r"[a-z0-9]+(?:-[a-z0-9]+)*", text_field(claim, "id")):
        raise ValueError(f"{where}.id must be a lowercase slug")
    text_field(claim, "title")
    text_field(claim, "statement")
    if claim.get("witness") is not None:
        text_field(claim, "witness")
    string_list(claim.get("hypotheses", []), f"{where}.hypotheses")
    targets = claim.get("catalogue", [])
    if not isinstance(targets, list):
        raise ValueError(f"{where}.catalogue must be an array")
    for position, target in enumerate(targets):
        catalogue_target(target, f"{where}.catalogue[{position}]")
    if targets and claim.get("witness") is None:
        raise ValueError(f"{where} links catalogue records but has no witness")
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
    fields(config, "manifest", ("schema_version", "title", "lean", "nodes"), ("verification",))
    if type(config["schema_version"]) is not int or config["schema_version"] != 1:
        raise ValueError("schema_version must be 1")
    text_field(config, "title")
    if "verification" in config and not (isinstance(config["verification"], str)
                                         and VERIFICATION_ID.fullmatch(config["verification"])):
        raise ValueError("verification must be an Open TANUKI verification ID")
    lean = config["lean"]
    fields(lean, "lean", ("modules",), ("project", "allowed_axioms"))
    modules = string_list(lean["modules"], "lean.modules")
    if not modules or any(not MODULE_NAME.fullmatch(module) for module in modules):
        raise ValueError("lean.modules must list one or more Lean module names")
    if "project" in lean:
        text_field(lean, "project")
    string_list(lean.get("allowed_axioms", DEFAULT_AXIOMS), "lean.allowed_axioms")

    claims = config["nodes"]
    if not isinstance(claims, list) or not claims:
        raise ValueError("nodes must list at least one statement node")
    for index, claim in enumerate(claims):
        validate_node(claim, index)
    for key in ("id", "statement", "witness"):
        names = [claim[key] for claim in claims if claim.get(key) is not None]
        if len(set(names)) != len(names):
            raise ValueError(f"Each statement node must have a unique {key}")
    targets = [catalogue_target(target, "catalogue") for claim in claims for target in claim.get("catalogue", [])]
    if len(set(targets)) != len(targets):
        raise ValueError("Each catalogue record must be linked from one statement node")
    if targets and "verification" not in config:
        raise ValueError("A manifest that links catalogue records must name its verification")
    return config, sha256(raw)


def toolchain_version(project):
    """Return the Lean version that the project's toolchain file pins."""
    path = project / "lean-toolchain"
    if not path.is_file():
        raise ValueError(f"{project} has no lean-toolchain file")
    text = path.read_text(encoding="utf-8").strip()
    match = TOOLCHAIN.fullmatch(text)
    if not match:
        raise ValueError(f"{path} must name a leanprover/lean4 release, not {text!r}")
    return text, match[1]


def select_exporter(version):
    """Return the exporter tested with this Lean version."""
    table = json.loads((ROOT / "lean/versions.json").read_text(encoding="utf-8"))
    if version not in table:
        raise ValueError(f"The exporter has not been tested with Lean {version}; "
                         f"tested versions are {', '.join(sorted(table))}")
    return ROOT / "lean" / table[version]


def lake_packages(project):
    """Read the dependency pins and the directories of Git packages."""
    path = project / "lake-manifest.json"
    if not path.is_file():
        return None, [], {}
    raw = path.read_bytes()
    manifest = json.loads(raw)
    directory = project / manifest.get("packagesDir", ".lake/packages")
    packages, pinned = [], {}
    for package in manifest.get("packages", []):
        name = package["name"]
        if package.get("type") == "git":
            packages.append(dict(name=name, type="git", url=package.get("url"), rev=package["rev"]))
            pinned[f"package:{name}"] = (package["rev"], (directory / name).resolve())
        else:
            packages.append(dict(name=name, type=package.get("type"), dir=package.get("dir")))
    return sha256(raw), sorted(packages, key=lambda package: package["name"]), pinned


def compile_lean(config, project, lake, exporter, pinned):
    modules = config["lean"]["modules"]
    claims = [dict(id=c["id"], statement=c["statement"], witness=c.get("witness")) for c in config["nodes"]]
    pins = [dict(origin=origin, directory=str(directory)) for origin, (_, directory) in sorted(pinned.items())]
    imports = "\n".join(f"import {module}" for module in modules)
    lean_source = exporter.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="proof-graph-") as temporary:
        directory = Path(temporary)
        export = directory / "Export.lean"
        export.write_text(lean_source.replace("-- PROJECT_IMPORTS", imports), encoding="utf-8")
        (directory / "input.json").write_text(json.dumps(dict(modules=modules, nodes=claims, pinned=pins)),
                                              encoding="utf-8")
        env = dict(os.environ, PROOF_GRAPH_EXPORT_DIR=str(directory))
        subprocess.run([lake, "env", "lean", str(export)], cwd=project, env=env, check=True)
        return json.loads((directory / "compiled.json").read_text(encoding="utf-8"))


def components(graph):
    """Return the strongly connected components, each after every component it reaches."""
    index, low, stack, on_stack, result = {}, {}, [], set(), []
    for root in sorted(graph):
        if root in index:
            continue
        index[root] = low[root] = len(index)
        stack.append(root)
        on_stack.add(root)
        work = [(root, iter(graph[root]))]
        while work:
            node, children = work[-1]
            for child in children:
                if child not in index:
                    index[child] = low[child] = len(index)
                    stack.append(child)
                    on_stack.add(child)
                    work.append((child, iter(graph[child])))
                    break
                if child in on_stack:
                    low[node] = min(low[node], index[child])
            else:
                work.pop()
                if work:
                    parent = work[-1][0]
                    low[parent] = min(low[parent], low[node])
                if low[node] == index[node]:
                    component = []
                    while True:
                        member = stack.pop()
                        on_stack.discard(member)
                        component.append(member)
                        if member == node:
                            break
                    result.append(sorted(component))
    return result


def fingerprints(constants, pins):
    """Hash each declaration together with everything its meaning depends on.

    A local declaration is hashed by its serialized content and the hashes of
    the declarations it refers to, where declarations that refer to each other,
    such as an inductive type and its constructors, are hashed as one group. A
    declaration from a pinned origin is hashed by its name and the pin.
    """
    hashes, local = {}, {}
    for record in constants:
        name = record["name"]
        if "origin" in record:
            origin = record["origin"]
            hashes[name] = sha256(canonical([FINGERPRINT_SCHEME, "pinned", origin, pins[origin], name]))
        else:
            local[name] = (record["content"], sorted(set(record["references"])))
    for name, (_, references) in local.items():
        missing = [ref for ref in references if ref not in local and ref not in hashes]
        if missing:
            raise ValueError(f"The export of {name} omits its references {', '.join(missing)}")
    graph = {name: [ref for ref in references if ref in local] for name, (_, references) in local.items()}
    for component in components(graph):
        members = set(component)
        group = sha256(canonical([
            [name, local[name][0], [[ref, "group" if ref in members else hashes[ref]] for ref in local[name][1]]]
            for name in component]))
        for name in component:
            hashes[name] = sha256(canonical([FINGERPRINT_SCHEME, "local", group, name]))
    return hashes


def build_record(config, manifest_hash, compiled, project, exporter, toolchain, packages):
    lakefiles = {path.name: sha256(path.read_bytes())
                 for path in (project / "lakefile.lean", project / "lakefile.toml") if path.is_file()}
    sources = {record["module"]: sha256(Path(record["path"]).read_bytes()) for record in compiled["sources"]}
    manifest_hash_lake, package_list, _ = packages
    return {
        "lean_version": compiled["lean_version"],
        "lean_githash": compiled["lean_githash"],
        "toolchain": toolchain,
        "exporter_sha256": sha256(exporter.read_bytes()),
        "manifest_sha256": manifest_hash,
        "lakefiles": lakefiles,
        "lake_manifest_sha256": manifest_hash_lake,
        "packages": package_list,
        "sources": dict(sorted(sources.items())),
        "modules": config["lean"]["modules"],
        "allowed_axioms": sorted(set(config["lean"].get("allowed_axioms", DEFAULT_AXIOMS)) - {"sorryAx"}),
    }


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


def open_premises(nodes):
    """Map each node with a witness to the nodes without one that it rests on."""
    by_id = {node["id"]: node for node in nodes}
    result = {}

    def visit(claim_id, trail):
        if claim_id in result:
            return result[claim_id]
        if claim_id in trail:
            cycle = trail[trail.index(claim_id):] + [claim_id]
            raise ValueError(f"Statement nodes assume each other in a cycle: {' -> '.join(cycle)}")
        found = set()
        for premise in by_id[claim_id]["premises"]:
            found |= visit(premise, trail + [claim_id]) if by_id[premise]["witness"] else {premise}
        result[claim_id] = found
        return found

    for node in nodes:
        visit(node["id"], [])
    return {claim_id: sorted(found) for claim_id, found in result.items() if by_id[claim_id]["witness"]}


def check_hypotheses(claim, record, statements):
    """Require every assumed proposition to be a node or a listed hypothesis."""
    declared = set(claim.get("hypotheses", []))
    assumed = set(record["hypothesis_propositions"]) - statements.keys()
    undeclared = sorted(assumed - declared)
    if undeclared:
        raise ValueError(f"{claim['id']} assumes {', '.join(undeclared)}, which no statement node states; "
                         "add a node for each, or list them in hypotheses")
    claimed = sorted(declared & statements.keys())
    if claimed:
        raise ValueError(f"{claim['id']} lists the node statements {', '.join(claimed)} in hypotheses")
    unused = sorted(declared - assumed)
    if unused:
        raise ValueError(f"{claim['id']} lists hypotheses {', '.join(unused)} that its statement does not assume")


def make_graph(config, compiled, build, pins):
    allowed = set(build["allowed_axioms"])
    metadata = {record["id"]: record for record in compiled["nodes"]}
    statements = {record["statement"]: record["id"] for record in metadata.values()}
    if len(statements) != len(metadata):
        raise ValueError("Each statement node must name a different compiled statement")
    witnesses = [record["witness"] for record in metadata.values() if record["witness"]]
    if len(witnesses) != len(set(witnesses)):
        raise ValueError("Each witness must belong to one statement node")
    hashes = fingerprints(compiled["constants"], pins)

    nodes = []
    premise_edges = []
    for claim in config["nodes"]:
        claim_id = claim["id"]
        record = metadata[claim_id]
        axioms = sorted(set(record["axioms"]))
        unexpected = sorted(set(axioms) - allowed)
        if unexpected:
            raise ValueError(f"{claim_id} uses disallowed axioms {', '.join(unexpected)}")
        check_hypotheses(claim, record, statements)
        premises = sorted({statements[name] for name in record["hypothesis_references"]
                           if name in statements} - {claim_id})
        premise_edges.extend(dict(source=premise, target=claim_id, kind="premise") for premise in premises)
        nodes.append({
            "id": claim_id,
            "title": claim["title"],
            "statement": record["statement"],
            "statement_type": record["statement_type"],
            "statement_module": record["statement_module"],
            "statement_sha256": hashes[record["statement"]],
            "witness": record["witness"],
            "witness_type": record["witness_type"],
            "witness_module": record["witness_module"],
            "axioms": axioms,
            "premises": premises,
            "hypotheses": sorted(claim.get("hypotheses", [])),
            "sources": claim.get("sources", []),
            "catalogue": claim.get("catalogue", []),
        })

    unresolved = open_premises(nodes)
    for node in nodes:
        if node["witness"] is None:
            node["status"] = "open"
        else:
            node["open_premises"] = unresolved[node["id"]]
            node["status"] = "conditional" if node["open_premises"] else "proved"

    references = {
        record["name"]: {
            kind: sorted(set(record[kind])) for kind in ("value_references", "type_references")
        }
        for record in compiled["declarations"]
    }
    edges, evidence = proof_edges(nodes, references)
    graph = {
        "schema_version": 1,
        "title": config["title"],
        "build": build,
        "nodes": nodes,
        "edges": sorted(edges + premise_edges, key=lambda edge: (edge["source"], edge["target"], edge["kind"])),
        "reference_evidence": evidence,
    }
    if "verification" in config:
        graph["catalogue"] = catalogue_section(config["verification"], nodes)
    return graph


def catalogue_section(verification, nodes):
    """Describe each linked catalogue record as a target of the verification."""
    targets = []
    for node in nodes:
        for target in node["catalogue"]:
            targets.append((catalogue_target(target, "target"), {
                **target,
                "node": node["id"],
                "declaration": node["witness"],
                "formal_statement": node["statement_type"],
                "statement": node["statement"],
                "statement_sha256": node["statement_sha256"],
                "status": node["status"],
                "open_premises": node["open_premises"],
                "observed_axioms": node["axioms"],
            }))
    return {"verification": verification, "targets": [target for _, target in sorted(targets)]}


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


def build_graph(manifest, lake="lake"):
    """Compile the project that a manifest describes and return its graph."""
    config, manifest_hash = load_manifest(manifest)
    project = (manifest.parent / config["lean"].get("project", ".")).resolve()
    toolchain, version = toolchain_version(project)
    exporter = select_exporter(version)
    subprocess.run([lake, "build", *[f"+{module}" for module in config["lean"]["modules"]]], cwd=project, check=True)
    packages = lake_packages(project)
    pinned = packages[2]
    compiled = compile_lean(config, project, lake, exporter, pinned)
    if compiled["lean_version"] != version:
        raise ValueError(f"lean-toolchain pins Lean {version}, but Lake ran Lean {compiled['lean_version']}")
    pins = {origin: rev for origin, (rev, _) in pinned.items()}
    pins["lean"] = compiled["lean_githash"]
    build = build_record(config, manifest_hash, compiled, project, exporter, toolchain, packages)
    return make_graph(config, compiled, build, pins)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="JSON manifest listing Lean modules and statement nodes")
    parser.add_argument("--output", type=Path, default=Path("build/proof-graph"), help="artifact directory")
    parser.add_argument("--check", action="store_true", help="replay the build and compare existing artifacts")
    parser.add_argument("--lake", default="lake", help="Lake executable, if unavailable on PATH")
    args = parser.parse_args()
    try:
        lake = str(Path(args.lake).resolve()) if os.path.dirname(args.lake) else args.lake
        graph = build_graph(args.manifest.resolve(), lake)
        save(args.output, artifacts(graph), args.check)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"proof-graph: {error}\n")
    action = "Verified" if args.check else "Built"
    print(f"{action} {len(graph['nodes'])} statement nodes and {len(graph['edges'])} edges in {args.output}")


if __name__ == "__main__":
    main()
