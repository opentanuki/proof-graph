#!/usr/bin/env python3
"""Build and replay review graphs of Lean statements, definitions, and proofs."""

import argparse
from collections import defaultdict, deque
import hashlib
import json
import os
from pathlib import Path
import re
import resource
import subprocess
import tempfile
from urllib.parse import quote, urlsplit

from viewer import render_dot, render_site


ROOT = Path(__file__).resolve().parent
DEFAULT_AXIOMS = ["Classical.choice", "Quot.sound", "propext"]
MODULE_COMPONENT = r"(?:[^\W\d][\w'!?]*|«[^»/:@\\\x00-\x1f]+»)"
MODULE_NAME = re.compile(rf"{MODULE_COMPONENT}(?:\.{MODULE_COMPONENT})*")
SLUG = re.compile(r"[a-z0-9]+(?:-[a-z0-9]+)*")
TOOLCHAIN = re.compile(r"leanprover/lean4:v?(\S+)")
FINGERPRINT_SCHEME = "proof-graph statement v1"
# identifiers of Open TANUKI catalogue records, by type prefix
CATALOGUE_ID = re.compile(r"(?:MOD|MEAS|[DOMQRACIVBP])(?:[0-9]{6}|[1-9][0-9]{6,})")
# generated names that the declaration view leaves out
INTERNAL_NAME = re.compile(r"(?:^|\.)(?:_|(?:match|proof|eq|omega)_[0-9_]+(?:\.|$))")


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


def validate_certificate(certificate, where):
    fields(certificate, where, ("formula", "dimacs", "format"), ("proof",))
    text_field(certificate, "formula")
    text_field(certificate, "dimacs")
    if not SLUG.fullmatch(text_field(certificate, "format")):
        raise ValueError(f"{where}.format must be a lowercase name such as lrat or drat")
    if "proof" in certificate:
        text_field(certificate, "proof")


def validate_node(node, index):
    where = f"nodes[{index}]"
    fields(node, where, ("id", "title", "statement"),
           ("witness", "certificate", "sources", "catalogue", "hypotheses", "informal"))
    if not SLUG.fullmatch(text_field(node, "id")):
        raise ValueError(f"{where}.id must be a lowercase slug")
    text_field(node, "title")
    text_field(node, "statement")
    if "informal" in node:
        text_field(node, "informal")
    if node.get("witness") is not None:
        text_field(node, "witness")
    if "certificate" in node:
        if node.get("witness") is not None:
            raise ValueError(f"{where} has both a witness and a certificate")
        validate_certificate(node["certificate"], f"{where}.certificate")
    string_list(node.get("hypotheses", []), f"{where}.hypotheses")
    records = string_list(node.get("catalogue", []), f"{where}.catalogue")
    if any(not CATALOGUE_ID.fullmatch(record) for record in records):
        raise ValueError(f"{where}.catalogue must list Open TANUKI catalogue identifiers")
    sources = node.get("sources", [])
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
    fields(config, "manifest", ("schema_version", "title", "lean", "nodes"), ("definitions",))
    if type(config["schema_version"]) is not int or config["schema_version"] != 1:
        raise ValueError("schema_version must be 1")
    text_field(config, "title")
    lean = config["lean"]
    fields(lean, "lean", ("modules",), ("project", "allowed_axioms", "review_packages", "repository"))
    modules = string_list(lean["modules"], "lean.modules")
    if not modules or any(not MODULE_NAME.fullmatch(module) for module in modules):
        raise ValueError("lean.modules must list one or more Lean module names")
    if "project" in lean:
        text_field(lean, "project")
    string_list(lean.get("allowed_axioms", DEFAULT_AXIOMS), "lean.allowed_axioms")
    string_list(lean.get("review_packages", []), "lean.review_packages")
    if "repository" in lean:
        fields(lean["repository"], "lean.repository", ("url", "rev"))
        text_field(lean["repository"], "url")
        text_field(lean["repository"], "rev")

    nodes = config["nodes"]
    if not isinstance(nodes, list) or not nodes:
        raise ValueError("nodes must list at least one statement node")
    for index, node in enumerate(nodes):
        validate_node(node, index)
    for key in ("id", "statement", "witness"):
        names = [node[key] for node in nodes if node.get(key) is not None]
        if len(set(names)) != len(names):
            raise ValueError(f"Each statement node must have a unique {key}")
    definitions = config.get("definitions", [])
    if not isinstance(definitions, list):
        raise ValueError("definitions must be an array")
    for index, definition in enumerate(definitions):
        where = f"definitions[{index}]"
        fields(definition, where, ("id", "title", "declaration"), ("informal",))
        if not SLUG.fullmatch(text_field(definition, "id")):
            raise ValueError(f"{where}.id must be a lowercase slug")
        text_field(definition, "title")
        text_field(definition, "declaration")
        if "informal" in definition:
            text_field(definition, "informal")
    ids = [node["id"] for node in nodes] + [definition["id"] for definition in definitions]
    declarations = [definition["declaration"] for definition in definitions]
    if len(set(ids)) != len(ids) or len(set(declarations)) != len(declarations):
        raise ValueError("Statement nodes and definitions must have unique identifiers and declarations")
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


def lake_packages(project, review):
    """Read the dependency pins, separating Git packages under review from pinned ones."""
    path = project / "lake-manifest.json"
    if not path.is_file():
        if review:
            raise ValueError("lean.review_packages needs a lake-manifest.json")
        return None, [], {}, {}
    raw = path.read_bytes()
    manifest = json.loads(raw)
    directory = project / manifest.get("packagesDir", ".lake/packages")
    packages, pinned, reviewed = [], {}, {}
    for package in manifest.get("packages", []):
        name = package["name"]
        if package.get("type") == "git":
            entry = dict(name=name, type="git", url=package.get("url"), rev=package["rev"])
            if name in review:
                entry["review"] = True
                reviewed[name] = (package.get("url"), package["rev"], (directory / name).resolve())
            else:
                pinned[f"package:{name}"] = (package["rev"], (directory / name).resolve())
            packages.append(entry)
        else:
            packages.append(dict(name=name, type=package.get("type"), dir=package.get("dir")))
    unknown = sorted(set(review) - reviewed.keys())
    if unknown:
        raise ValueError(f"lean.review_packages names {', '.join(unknown)}, "
                         "which lake-manifest.json does not list as Git dependencies")
    return sha256(raw), sorted(packages, key=lambda package: package["name"]), pinned, reviewed


class Limits:
    """Bounds on the Lake and Lean processes that a build starts."""

    def __init__(self, jobs=None, memory_gib=None):
        self.jobs, self.memory_gib = jobs, memory_gib

    def environment(self, base=None):
        env = dict(os.environ if base is None else base)
        if self.jobs:
            # Lake runs its jobs on Lean's worker pool, whose size this sets
            env["LEAN_NUM_THREADS"] = str(self.jobs)
        return env

    def lean_arguments(self):
        # elaboration threads, which otherwise default to one per core
        return [f"-j{self.jobs}"] if self.jobs else []

    def apply(self):
        if self.memory_gib:
            limit = int(self.memory_gib * 1024 ** 3)
            resource.setrlimit(resource.RLIMIT_AS, (limit, limit))

    def run(self, command, env=None, **kwargs):
        return subprocess.run(command, env=self.environment(env), preexec_fn=self.apply, **kwargs)


def lake_environment(project, lake, limits):
    """Return the environment in which Lake runs Lean for the project."""
    output = limits.run([lake, "env", "env", "-0"], cwd=project, check=True, stdout=subprocess.PIPE).stdout
    return dict(item.split("=", 1) for item in output.decode("utf-8").split("\0") if "=" in item)


def compile_lean(config, project, lake, exporter, pinned, prebuilt, limits):
    modules = config["lean"]["modules"]
    nodes = [dict(id=node["id"], statement=node["statement"], witness=node.get("witness"),
                  formula=node.get("certificate", {}).get("formula")) for node in config["nodes"]]
    pins = [dict(origin=origin, directory=str(directory)) for origin, (_, directory) in sorted(pinned.items())]
    imports = "\n".join(f"import {module}" for module in modules)
    lean_source = exporter.read_text(encoding="utf-8")
    with tempfile.TemporaryDirectory(prefix="proof-graph-") as temporary:
        directory = Path(temporary)
        export = directory / "Export.lean"
        export.write_text(lean_source.replace("-- PROJECT_IMPORTS", imports), encoding="utf-8")
        (directory / "input.json").write_text(json.dumps(dict(modules=modules, nodes=nodes, pinned=pins)),
                                              encoding="utf-8")
        if prebuilt is None:
            env = dict(os.environ, PROOF_GRAPH_EXPORT_DIR=str(directory))
            limits.run([lake, "env", "lean", *limits.lean_arguments(), str(export)], cwd=project, env=env, check=True)
        else:
            # compiled modules in the prebuilt directory take precedence over Lake's build
            env = lake_environment(project, lake, limits)
            env["LEAN_PATH"] = os.pathsep.join(filter(None, [str(prebuilt), env.get("LEAN_PATH")]))
            env["PROOF_GRAPH_EXPORT_DIR"] = str(directory)
            limits.run(["lean", *limits.lean_arguments(), str(export)], cwd=project, env=env, check=True)
        return json.loads((directory / "compiled.json").read_text(encoding="utf-8"))


def parse_dimacs(text, where):
    """Return the variable count and the ordered clauses of a DIMACS CNF file."""
    header, literals = None, []
    for line in text.splitlines():
        stripped = line.strip()
        if not stripped or stripped.startswith("c"):
            continue
        if stripped.startswith("p"):
            parts = stripped.split()
            if header is not None or len(parts) != 4 or parts[1] != "cnf":
                raise ValueError(f"{where} has an invalid problem line {stripped!r}")
            header = int(parts[2]), int(parts[3])
            continue
        if header is None:
            raise ValueError(f"{where} has clauses before its problem line")
        literals.extend(int(token) for token in stripped.split())
    if header is None:
        raise ValueError(f"{where} has no problem line")
    if literals and literals[-1] != 0:
        raise ValueError(f"{where} ends inside a clause")
    clauses, clause = [], []
    for literal in literals:
        if literal == 0:
            clauses.append(tuple(clause))
            clause = []
        elif abs(literal) > header[0]:
            raise ValueError(f"{where} uses variable {abs(literal)} beyond its {header[0]} variables")
        else:
            clause.append(literal)
    if len(clauses) != header[1]:
        raise ValueError(f"{where} declares {header[1]} clauses but contains {len(clauses)}")
    return header[0], clauses


def check_certificate(node, record, base):
    """Compare a certificate's CNF file with the formula in the Lean statement."""
    certificate = node["certificate"]
    path = base / certificate["dimacs"]
    data = path.read_bytes()
    variables, clauses = parse_dimacs(data.decode("utf-8"), certificate["dimacs"])
    _, expected = parse_dimacs(record["dimacs"], f"the formula {certificate['formula']}")
    if clauses != expected:
        if len(clauses) != len(expected):
            raise ValueError(f"{node['id']}: {certificate['dimacs']} has {len(clauses)} clauses, "
                             f"but {certificate['formula']} has {len(expected)}")
        index = next(i for i, (a, b) in enumerate(zip(clauses, expected)) if a != b)
        raise ValueError(f"{node['id']}: clause {index + 1} of {certificate['dimacs']} is {list(clauses[index])}, "
                         f"but in {certificate['formula']} it is {list(expected[index])}")
    result = {
        "formula": certificate["formula"],
        "format": certificate["format"],
        "dimacs": {"path": certificate["dimacs"], "sha256": sha256(data),
                   "variables": variables, "clauses": len(clauses)},
    }
    if "proof" in certificate:
        result["proof"] = {"path": certificate["proof"], "sha256": sha256((base / certificate["proof"]).read_bytes())}
    return result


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


def source_text(info, paths, cache):
    """Return the source of a declaration, including its documentation."""
    location = info["range"]
    module = info["module"]
    if location is None or module not in paths:
        return None
    if module not in cache:
        cache[module] = Path(paths[module]).read_text(encoding="utf-8").splitlines(keepends=True)
    lines = cache[module][location["line"] - 1:location["end_line"]]
    if not lines:
        return None
    if len(lines) == 1:
        return lines[0][location["column"]:location["end_column"]]
    return "".join([lines[0][location["column"]:], *lines[1:-1], lines[-1][:location["end_column"]]])


def theorem_statement(text):
    """Cut the proof from the source of a theorem, leaving its documentation and statement."""
    depth, index = 0, 0
    openers, closers = "([{⟨⦃", ")]}⟩⦄"
    while index < len(text):
        if text.startswith("--", index):
            end = text.find("\n", index)
            index = len(text) if end < 0 else end
            continue
        if text.startswith("/-", index):
            nesting, index = 1, index + 2
            while index < len(text) and nesting:
                if text.startswith("/-", index):
                    nesting, index = nesting + 1, index + 2
                elif text.startswith("-/", index):
                    nesting, index = nesting - 1, index + 2
                else:
                    index += 1
            continue
        char = text[index]
        if char == '"':
            index += 1
            while index < len(text) and text[index] != '"':
                index += 2 if text[index] == "\\" else 1
        elif char in openers:
            depth += 1
        elif char in closers:
            depth -= 1
        elif depth == 0 and text.startswith(":=", index):
            return text[:index].rstrip()
        elif depth == 0 and char == "|" and text[:index].rstrip(" \t").endswith("\n"):
            return text[:index].rstrip()
        index += 1
    return None


def source_links(compiled, project, repository, reviewed):
    """Map each local module to a link to its source file at a pinned revision."""
    roots = [(directory, url, rev) for url, rev, directory in reviewed.values()]
    if repository:
        roots.append((project, repository["url"], repository["rev"]))
    links = {}
    for record in compiled["sources"]:
        path = Path(record["path"]).resolve()
        for directory, url, rev in roots:
            if path.is_relative_to(directory):
                match = re.fullmatch(r"(?:https://github\.com/|git@github\.com:)([^/]+/[^/]+?)(?:\.git)?/?", url or "")
                if match:
                    links[record["module"]] = (f"https://github.com/{match[1]}/blob/{rev}/"
                                               f"{quote(path.relative_to(directory).as_posix())}")
                break
    return links


def check_repository(project, repository, compiled, reviewed):
    """Require the project's own sources to match their content at the stated revision."""
    packages = [directory for _, _, directory in reviewed.values()]
    paths = [Path(record["path"]).resolve() for record in compiled["sources"]]
    paths = [str(path.relative_to(project)) for path in paths
             if path.is_relative_to(project) and not any(path.is_relative_to(d) for d in packages)
             and ".lake" not in path.relative_to(project).parts]
    if not paths:
        return
    git = ["git", "-C", str(project)]
    tracked = subprocess.run([*git, "ls-files", "--error-unmatch", "--", *paths], capture_output=True)
    changed = subprocess.run([*git, "diff", "--quiet", repository["rev"], "--", *paths], capture_output=True)
    if tracked.returncode or changed.returncode:
        raise ValueError(f"The sources of {project} differ from revision {repository['rev']} of lean.repository")


def declaration_entries(compiled, hashes, statements, links):
    """Group the declarations that the statements depend on by the source declaration that produced them.

    Each entry gives the source of its declaration, cut before the proof for a
    theorem, with a link to the source file when one is known.
    """
    owners = {record["name"]: record for record in compiled["owners"]}
    local = {record["name"]: record for record in compiled["constants"] if "content" in record}
    pinned = {record["name"]: record["origin"] for record in compiled["constants"] if "origin" in record}
    paths = {record["module"]: record["path"] for record in compiled["sources"]}
    members = defaultdict(list)
    for name, record in local.items():
        members[record["owner"]].append(name)
    cache = {}

    def describe(owner):
        info = owners[owner]
        text = source_text(info, paths, cache)
        if text is not None and info["kind"] == "theorem":
            text = theorem_statement(text)
        line = info["range"]["line"] if info["range"] else None
        link = links.get(info["module"])
        return {
            "name": owner,
            "display_name": info["display_name"],
            "private": info["private"],
            "kind": info["kind"],
            "module": info["module"],
            "line": line,
            "url": f"{link}#L{line}" if link and line else link,
            "doc": info["doc"],
            "signature": info["signature"],
            "source": text,
        }

    entries = {}
    for owner, names in sorted(members.items()):
        refs = {ref for name in names for ref in local[name]["references"]}
        entries[owner] = {
            **describe(owner),
            "sha256": hashes[owner] if owner in hashes else sha256(canonical(sorted(hashes[n] for n in names))),
            "uses": sorted({local[ref]["owner"] for ref in refs if ref in local} - {owner}),
            "external": [{"name": ref, "origin": pinned[ref]}
                         for ref in sorted(ref for ref in refs if ref in pinned and not INTERNAL_NAME.search(ref))],
        }
    used_by = defaultdict(set)
    for owner, entry in entries.items():
        for use in entry["uses"]:
            used_by[use].add(owner)
    for owner, entry in entries.items():
        entry["used_by"] = sorted(used_by[owner])
    cited = {name for record in compiled["lemmas"] for name in record["lemmas"]}
    lemmas = {name: describe(name) for name in sorted(cited)}
    return entries, lemmas, {name: record["owner"] for name, record in local.items()}


def build_record(config, manifest_hash, compiled, project, exporter, toolchain, packages, prebuilt):
    lakefiles = {path.name: sha256(path.read_bytes())
                 for path in (project / "lakefile.lean", project / "lakefile.toml") if path.is_file()}
    sources = {record["module"]: sha256(Path(record["path"]).read_bytes()) for record in compiled["sources"]}
    manifest_hash_lake, package_list = packages[:2]
    record = {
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
        "prebuilt": prebuilt,
    }
    if "repository" in config["lean"]:
        record["repository"] = config["lean"]["repository"]
    return record


def neighbors(references, name):
    refs = references[name]
    return sorted(set(refs["value_references"]) | set(refs["type_references"]))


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
            queue.extend((neighbor, name) for neighbor in neighbors(references, name) if neighbor not in parents)
    return edges, {name: references[name] for name in sorted(evidence)}


def rests_on(nodes):
    """Map each node with a witness to the open and certified nodes it rests on."""
    by_id = {node["id"]: node for node in nodes}
    result = {}

    def visit(node_id, trail):
        if node_id in result:
            return result[node_id]
        if node_id in trail:
            cycle = trail[trail.index(node_id):] + [node_id]
            raise ValueError(f"Statement nodes assume each other in a cycle: {' -> '.join(cycle)}")
        found_open, found_certified = set(), set()
        for premise in by_id[node_id]["premises"]:
            if by_id[premise]["witness"]:
                premise_open, premise_certified = visit(premise, trail + [node_id])
                found_open |= premise_open
                found_certified |= premise_certified
            elif by_id[premise]["certificate"] is not None:
                found_certified.add(premise)
            else:
                found_open.add(premise)
        result[node_id] = (found_open, found_certified)
        return result[node_id]

    for node in nodes:
        if node["witness"]:
            visit(node["id"], [])
    return {node_id: (sorted(found_open), sorted(certified)) for node_id, (found_open, certified) in result.items()
            if by_id[node_id]["witness"]}


def check_hypotheses(node, record, statements):
    """Require every assumed proposition to be a node or a listed hypothesis."""
    declared = set(node.get("hypotheses", []))
    assumed = set(record["hypothesis_propositions"]) - statements.keys()
    undeclared = sorted(assumed - declared)
    if undeclared:
        raise ValueError(f"{node['id']} assumes {', '.join(undeclared)}, which no statement node states; "
                         "add a node for each, or list them in hypotheses")
    claimed = sorted(declared & statements.keys())
    if claimed:
        raise ValueError(f"{node['id']} lists the node statements {', '.join(claimed)} in hypotheses")
    unused = sorted(declared - assumed)
    if unused:
        raise ValueError(f"{node['id']} lists hypotheses {', '.join(unused)} that its statement does not assume")


def definition_layer(config, nodes, entries):
    """The definitions that the manifest lists, drawn below the statements so that a reviewer sees what each
    statement is about, with an edge from a definition to every statement that uses it, directly or through named
    propositions and definitions that the manifest does not list."""
    listed = {definition["declaration"]: definition for definition in config.get("definitions", [])}
    for name in listed:
        if name not in entries:
            raise ValueError(f"The definition {name} is not among the declarations that the statements use")
    layer = []
    for definition in config.get("definitions", []):
        entry = entries[definition["declaration"]]
        layer.append({
            "id": definition["id"], "kind": "definition", "title": definition["title"],
            "informal": definition.get("informal"), "status": "definition",
            "statement": definition["declaration"], "statement_type": entry["signature"],
            "statement_module": entry["module"], "statement_sha256": entry.get("sha256"),
            "statement_declaration": definition["declaration"], "review_declarations": [],
            "witness": None, "witness_type": None, "witness_module": None, "certificate": None,
            "lemmas": [], "axioms": [], "premises": [], "hypotheses": [], "sources": [], "catalogue": [],
            "open_premises": [], "certificates": [],
        })
    edges = []
    # a listed definition that uses another listed definition is drawn above it, so that most of the edges from
    # the definitions to the statements are implied and left out of the drawing
    for definition in config.get("definitions", []):
        stack, seen, found = list(entries[definition["declaration"]].get("uses", [])), set(), set()
        while stack:
            name = stack.pop()
            if name in seen or name not in entries:
                continue
            seen.add(name)
            if name in listed and name != definition["declaration"]:
                found.add(listed[name]["id"])
                continue
            stack.extend(entries[name].get("uses", []))
        edges += [dict(source=used, target=definition["id"], kind="definition") for used in sorted(found)]
    for node in nodes:
        start = node["statement_declaration"]
        stack, seen, found = [start], set(), set()
        while stack:
            name = stack.pop()
            if name is None or name in seen or name not in entries:
                continue
            seen.add(name)
            if name in listed and name != start:
                found.add(listed[name]["id"])
                continue
            stack.extend(entries[name].get("uses", []))
        edges += [dict(source=definition, target=node["id"], kind="definition") for definition in sorted(found)]
    return layer, edges


def make_graph(config, compiled, build, pins, base, links):
    allowed = set(build["allowed_axioms"])
    metadata = {record["id"]: record for record in compiled["nodes"]}
    statements = {record["statement"]: record["id"] for record in metadata.values()}
    if len(statements) != len(metadata):
        raise ValueError("Each statement node must name a different compiled statement")
    witnesses = [record["witness"] for record in metadata.values() if record["witness"]]
    if len(witnesses) != len(set(witnesses)):
        raise ValueError("Each witness must belong to one statement node")
    hashes = fingerprints(compiled["constants"], pins)
    entries, lemmas, owner_of = declaration_entries(compiled, hashes, statements, links)
    cited = {record["witness"]: record["lemmas"] for record in compiled["lemmas"]}
    references = {
        record["name"]: {
            kind: sorted(set(record[kind])) for kind in ("value_references", "type_references")
        }
        for record in compiled["declarations"]
    }

    def reachable(start):
        found, pending = set(), [start]
        while pending:
            name = pending.pop()
            if name in entries and name not in found:
                found.add(name)
                pending.extend(entries[name]["uses"])
        return found

    nodes = []
    premise_edges = []
    # every node whose hypotheses do not match its statement is reported at once, so that one build lists them all
    problems = []
    for spec in config["nodes"]:
        node_id = spec["id"]
        record = metadata[node_id]
        axioms = sorted(set(record["axioms"]))
        unexpected = sorted(set(axioms) - allowed)
        if unexpected:
            raise ValueError(f"{node_id} uses disallowed axioms {', '.join(unexpected)}")
        try:
            check_hypotheses(spec, record, statements)
        except ValueError as error:
            problems.append(str(error))
            continue
        premises = sorted({statements[name] for name in record["hypothesis_references"]
                           if name in statements} - {node_id})
        premise_edges.extend(dict(source=premise, target=node_id, kind="premise") for premise in premises)
        statement_entry = owner_of.get(record["statement"])
        nodes.append({
            "id": node_id,
            "title": spec["title"],
            "informal": spec.get("informal"),
            "statement": record["statement"],
            "statement_type": record["statement_type"],
            "statement_module": record["statement_module"],
            "statement_sha256": hashes[record["statement"]],
            "statement_declaration": statement_entry,
            "review_declarations": sorted(reachable(statement_entry)) if statement_entry else [],
            "witness": record["witness"],
            "witness_type": record["witness_type"],
            "witness_module": record["witness_module"],
            "certificate": check_certificate(spec, record, base) if "certificate" in spec else None,
            "lemmas": sorted(cited.get(record["witness"], [])),
            "axioms": axioms,
            "premises": premises,
            "hypotheses": sorted(spec.get("hypotheses", [])),
            "sources": spec.get("sources", []),
            "catalogue": spec.get("catalogue", []),
        })

    if problems:
        raise ValueError("\n".join(problems))
    resting = rests_on(nodes)
    for node in nodes:
        if node["certificate"] is not None:
            node["status"] = "certified"
        elif node["witness"] is None:
            node["status"] = "open"
        else:
            node["open_premises"], node["certificates"] = resting[node["id"]]
            node["status"] = ("conditional" if node["open_premises"]
                              else "certified" if node["certificates"] else "proved")

    edges, evidence = proof_edges(nodes, references)
    definitions, definition_edges = definition_layer(config, nodes, entries)
    nodes = nodes + definitions
    edges = edges + definition_edges
    return {
        "schema_version": 1,
        "title": config["title"],
        "build": build,
        "nodes": nodes,
        "edges": sorted(edges + premise_edges, key=lambda edge: (edge["source"], edge["target"], edge["kind"])),
        "reference_evidence": evidence,
        "declarations": entries,
        "lemmas": lemmas,
    }


def draw(dot):
    return subprocess.run(["dot", "-Tsvg"], input=dot, encoding="utf-8", stdout=subprocess.PIPE, check=True).stdout


def artifacts(graph):
    dot = render_dot(graph)
    svg = draw(dot)
    return {
        "dependency_graph.json": json.dumps(graph, ensure_ascii=False, indent=2, sort_keys=True) + "\n",
        "dependency_graph.dot": dot,
        "dependency_graph.svg": svg,
        **render_site(graph, svg),
    }


def as_bytes(contents):
    return contents if isinstance(contents, bytes) else contents.encode("utf-8")


def save(output, files, check):
    if check:
        changed = []
        for name, contents in files.items():
            path = output / name
            if not path.is_file() or path.read_bytes() != as_bytes(contents):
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
            (staging / name).parent.mkdir(parents=True, exist_ok=True)
            (staging / name).write_bytes(as_bytes(contents))
        for name in files:
            (output / name).parent.mkdir(parents=True, exist_ok=True)
            (staging / name).replace(output / name)


def build_graph(manifest, lake="lake", prebuilt=None, limits=None):
    """Compile the project that a manifest describes, or read its prebuilt modules, and return its graph."""
    limits = limits or Limits()
    config, manifest_hash = load_manifest(manifest)
    project = (manifest.parent / config["lean"].get("project", ".")).resolve()
    toolchain, version = toolchain_version(project)
    exporter = select_exporter(version)
    if prebuilt is None:
        limits.run([lake, "build", *[f"+{module}" for module in config["lean"]["modules"]]],
                   cwd=project, check=True)
    elif not prebuilt.is_dir():
        raise ValueError(f"The prebuilt directory {prebuilt} does not exist")
    packages = lake_packages(project, config["lean"].get("review_packages", []))
    pinned, reviewed = packages[2], packages[3]
    compiled = compile_lean(config, project, lake, exporter, pinned, prebuilt, limits)
    if compiled["lean_version"] != version:
        raise ValueError(f"lean-toolchain pins Lean {version}, but Lake ran Lean {compiled['lean_version']}")
    repository = config["lean"].get("repository")
    if repository:
        check_repository(project, repository, compiled, reviewed)
    pins = {origin: rev for origin, (rev, _) in pinned.items()}
    pins["lean"] = compiled["lean_githash"]
    build = build_record(config, manifest_hash, compiled, project, exporter, toolchain, packages,
                         prebuilt is not None)
    links = source_links(compiled, project, repository, reviewed)
    return make_graph(config, compiled, build, pins, manifest.parent, links)


def main():
    parser = argparse.ArgumentParser(description=__doc__)
    parser.add_argument("manifest", type=Path, help="JSON manifest listing Lean modules and statement nodes")
    parser.add_argument("--output", type=Path, default=Path("build/proof-graph"), help="artifact directory")
    parser.add_argument("--check", action="store_true", help="replay the build and compare existing artifacts")
    parser.add_argument("--lake", default="lake", help="Lake executable, if unavailable on PATH")
    parser.add_argument("--prebuilt", type=Path,
                        help="directory of compiled project modules to read instead of building with Lake")
    parser.add_argument("--jobs", type=int, help="most Lean processes and threads to run at once")
    parser.add_argument("--memory", type=float, metavar="GIB",
                        help="address-space limit, in GiB, for each Lake and Lean process")
    args = parser.parse_args()
    try:
        lake = str(Path(args.lake).resolve()) if os.path.dirname(args.lake) else args.lake
        prebuilt = args.prebuilt.resolve() if args.prebuilt else None
        graph = build_graph(args.manifest.resolve(), lake, prebuilt, Limits(args.jobs, args.memory))
        save(args.output, artifacts(graph), args.check)
    except (ValueError, OSError, subprocess.CalledProcessError) as error:
        parser.exit(1, f"proof-graph: {error}\n")
    action = "Verified" if args.check else "Built"
    print(f"{action} {len(graph['nodes'])} statement nodes and {len(graph['edges'])} edges in {args.output}")


if __name__ == "__main__":
    main()
