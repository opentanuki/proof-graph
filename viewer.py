"""Render a review graph as a drawing and a self-contained page."""

from collections import defaultdict
import hashlib
from html import escape
import json
from pathlib import Path
from textwrap import fill
from urllib.parse import quote


COLORS = {
    "proved": ("#e8f4ed", "#44815e"),
    "certified": ("#e6f0fa", "#2f6690"),
    "conditional": ("#fff3d9", "#966919"),
    "open": ("#f4f5f8", "#66758a"),
}
# origins whose declarations appear in the Mathlib documentation
DOCUMENTED_ORIGINS = {"lean", "package:mathlib", "package:batteries"}


def render_dot(graph):
    lines = [
        'digraph "proof_graph" {',
        '  graph [rankdir=LR, bgcolor="transparent", nodesep=0.35, ranksep=0.65, pad=0.15]',
        '  node [shape=box, fontname="sans-serif", margin="0.18,0.12"]',
        '  edge [color="#526174", arrowsize=0.72]',
    ]
    for node in graph["nodes"]:
        node_id = node["id"]
        status = node["status"]
        label = fill(node["title"], width=29)
        if status != "proved":
            label += "\n" + status.capitalize()
        background, border = COLORS[status]
        attributes = {
            "label": label,
            "href": f"dependency_graph.html#node-{node_id}",
            "tooltip": f"{node['title']} ({status})",
            "style": "rounded,filled,dashed" if status == "open" else "rounded,filled",
            "fillcolor": background,
            "color": border,
        }
        attributes = ", ".join(f"{key}={json.dumps(value, ensure_ascii=False)}" for key, value in attributes.items())
        lines.append(f'  "{node_id}" [{attributes}]')
    for edge in graph["edges"]:
        style = ' [style=dashed, color="#966919"]' if edge["kind"] == "premise" else ""
        lines.append(f'  "{edge["source"]}" -> "{edge["target"]}"{style}')
    return "\n".join([*lines, "}", ""])


def anchor(name):
    return "decl-" + hashlib.sha256(name.encode("utf-8")).hexdigest()[:12]


def declaration_link(entries, name):
    return f'<a href="#{anchor(name)}"><code>{escape(entries[name]["display_name"])}</code></a>'


def source_location(entry):
    location = escape(entry["module"] or "")
    if entry["line"]:
        location += f", line {entry['line']}"
    if entry["url"]:
        location = f'<a href="{escape(entry["url"])}">{location}</a>'
    return f"<p><small>{location}</small></p>"


def node_links(titles, ids):
    return ", ".join(f'<a href="#node-{node_id}">{titles[node_id]}</a>' for node_id in ids)


def link_list(entries, names):
    return "<ul class=\"names\">" + "".join(f"<li>{declaration_link(entries, name)}</li>" for name in names) + "</ul>"


def render_certificate(certificate):
    dimacs = certificate["dimacs"]
    parts = [
        f'<p>Certificate in <code>{escape(certificate["format"])}</code> format for the formula '
        f'<code>{escape(certificate["formula"])}</code></p>',
        f'<p><small>CNF file <code>{escape(dimacs["path"])}</code>, {dimacs["variables"]} variables and '
        f'{dimacs["clauses"]} clauses, SHA-256 <code>{escape(dimacs["sha256"])}</code></small></p>',
    ]
    if "proof" in certificate:
        proof = certificate["proof"]
        parts.append(f'<p><small>Proof file <code>{escape(proof["path"])}</code>, '
                     f'SHA-256 <code>{escape(proof["sha256"])}</code></small></p>')
    return parts


def render_node(node, incoming, titles, entries, lemmas):
    node_id = node["id"]
    status = node["status"]
    parts = [
        f'<article id="node-{node_id}" class="statement">',
        f'<header><h3>{escape(node["title"])}</h3><span class="status {status}">{status.capitalize()}</span></header>',
        f'<p><code>{escape(node["statement"])}</code> <small>in <code>{escape(node["statement_module"])}</code></small></p>',
    ]
    entry = entries.get(node["statement_declaration"] or "")
    if entry and entry["source"]:
        parts.append(f'<pre>{escape(entry["source"])}</pre>')
        parts.append(f'<details><summary>Statement as Lean elaborates it</summary>'
                     f'<pre>{escape(node["statement_type"])}</pre></details>')
    else:
        parts.append(f'<pre>{escape(node["statement_type"])}</pre>')
    parts.append(f'<p><small>Statement fingerprint <code>{escape(node["statement_sha256"])}</code></small></p>')
    if node.get("open_premises"):
        parts.append(f"<p>Conditional on the open statement nodes {node_links(titles, node['open_premises'])}</p>")
    if node.get("certificates"):
        parts.append(f"<p>Rests on the certificates of {node_links(titles, node['certificates'])}</p>")
    if node["hypotheses"]:
        names = ", ".join(f"<code>{escape(name)}</code>" for name in node["hypotheses"])
        parts.append(f"<p>Ordinary hypotheses {names}</p>")
    if node["witness"]:
        parts.append(f'<p>Witness <code>{escape(node["witness"])}</code> '
                     f'<small>in <code>{escape(node["witness_module"])}</code></small></p>')
    if node["certificate"]:
        parts.extend(render_certificate(node["certificate"]))
    if node["axioms"]:
        axioms = ", ".join(f"<code>{escape(axiom)}</code>" for axiom in node["axioms"])
        parts.append(f"<p>Axioms {axioms}</p>")
    if node["catalogue"]:
        records = ", ".join(f"<code>{escape(record)}</code>" for record in node["catalogue"])
        parts.append(f"<p>Open TANUKI records {records}</p>")
    if node["sources"]:
        parts.append("<ul aria-label=\"Sources\">")
        for source in node["sources"]:
            label = escape(source["label"])
            if "url" in source:
                label = f'<a href="{escape(source["url"])}">{label}</a>'
            parts.append(f"<li>{label}</li>")
        parts.append("</ul>")
    if node["review_declarations"]:
        parts.append(f'<details><summary>Declarations to review ({len(node["review_declarations"])})</summary>'
                     f'{link_list(entries, node["review_declarations"])}</details>')
    if node["lemmas"]:
        parts.append(f'<details><summary>Lemmas cited in the proof ({len(node["lemmas"])})</summary>'
                     f'{link_list(lemmas, node["lemmas"])}</details>')
    if incoming:
        parts.append("<h4>Dependencies</h4><ul>")
        for edge in incoming:
            link = f'<a href="#node-{edge["source"]}">{titles[edge["source"]]}</a>'
            if edge["kind"] == "premise":
                parts.append(f"<li>{link} <small>assumed in a hypothesis</small></li>")
            else:
                steps = "".join(f'<li><code>{escape(name)}</code></li>' for name in edge["path"])
                parts.append(f"<li>{link}<details><summary>Compiled reference path</summary><ol>{steps}</ol></details></li>")
        parts.append("</ul>")
    return "\n".join([*parts, "</article>"])


def render_external(external):
    items = []
    for item in external:
        name = escape(item["name"])
        if item["origin"] in DOCUMENTED_ORIGINS:
            url = f'https://leanprover-community.github.io/mathlib4_docs/find/?pattern={quote(item["name"])}#doc'
            items.append(f'<li><a href="{escape(url)}"><code>{name}</code></a></li>')
        else:
            items.append(f'<li><code>{name}</code> <small>from {escape(item["origin"])}</small></li>')
    return f'<details><summary>Library declarations used ({len(external)})</summary><ul class="names">{"".join(items)}</ul></details>'


def render_lemma(entry):
    kind = "theorem (private)" if entry["private"] else "theorem"
    text = entry["source"] or entry["signature"]
    return "\n".join([
        f'<article id="{anchor(entry["name"])}" class="declaration">',
        f'<header><h3><code>{escape(entry["display_name"])}</code></h3><span class="kind">{kind}</span></header>',
        source_location(entry),
        f'<pre>{escape(text)}</pre>',
        "</article>",
    ])


def render_declaration(entry, entries):
    kind = escape(entry["kind"]) + (" (private)" if entry["private"] else "")
    parts = [
        f'<article id="{anchor(entry["name"])}" class="declaration">',
        f'<header><h3><code>{escape(entry["display_name"])}</code></h3><span class="kind">{kind}</span></header>',
        source_location(entry),
    ]
    if entry["source"]:
        parts.append(f'<pre>{escape(entry["source"])}</pre>')
    else:
        if entry["doc"]:
            parts.append(f'<p>{escape(entry["doc"].strip())}</p>')
        parts.append(f'<pre>{escape(entry["signature"])}</pre>')
    parts.append(f'<p><small>Fingerprint <code>{escape(entry["sha256"])}</code></small></p>')
    if entry["uses"]:
        parts.append(f'<p>Uses</p>{link_list(entries, entry["uses"])}')
    if entry["used_by"]:
        parts.append(f'<details><summary>Used by ({len(entry["used_by"])})</summary>'
                     f'{link_list(entries, entry["used_by"])}</details>')
    if entry["external"]:
        parts.append(render_external(entry["external"]))
    return "\n".join([*parts, "</article>"])


def render_html(graph, svg):
    titles = {node["id"]: escape(node["title"]) for node in graph["nodes"]}
    entries = graph["declarations"]
    lemmas = graph["lemmas"]
    incoming = defaultdict(list)
    for edge in graph["edges"]:
        incoming[edge["target"]].append(edge)
    statements = "\n".join(render_node(node, incoming[node["id"]], titles, entries, lemmas)
                           for node in graph["nodes"])

    def ordered(items):
        return sorted(items.values(), key=lambda entry: (entry["module"] or "", entry["line"] or 0, entry["name"]))

    reviewed = "\n".join(render_declaration(entry, entries) for entry in ordered(entries))
    cited = "\n".join(render_lemma(entry) for entry in ordered(lemmas))
    title = escape(graph["title"])
    lean_version = escape(graph["build"]["lean_version"])
    styles = Path(__file__).with_name("viewer.css").read_text(encoding="utf-8")
    diagram = svg[svg.index("<svg"):]
    return f"""<!doctype html>
<html lang="en">
<head>
  <meta charset="utf-8">
  <meta name="viewport" content="width=device-width, initial-scale=1">
  <title>{title}</title>
  <style>{styles}</style>
</head>
<body>
  <main>
    <header class="overview">
      <h1>{title}</h1>
      <p>{len(titles)} statement nodes · {len(entries)} declarations · Lean {lean_version}</p>
      <nav aria-label="Sections and exports">
        <a href="#nodes">Statement nodes</a>
        <a href="#review">Declarations to review</a>
        <a href="#lemmas">Cited lemmas</a>
        <a href="dependency_graph.json">JSON</a>
        <a href="dependency_graph.svg">SVG</a>
      </nav>
    </header>
    <section aria-labelledby="graph-title">
      <h2 id="graph-title">Dependency graph</h2>
      <p>Arrows point from prerequisite to dependent. Dashed arrows mark statements assumed in hypotheses.</p>
      <div class="diagram" role="region" aria-label="Proof graph" tabindex="0">{diagram}</div>
    </section>
    <section aria-labelledby="nodes">
      <h2 id="nodes">Statement nodes</h2>
      {statements}
    </section>
    <section aria-labelledby="review">
      <h2 id="review">Declarations to review</h2>
      <p>These declarations determine what the statements mean, so together they are everything that must be compared with the sources.</p>
      {reviewed}
    </section>
    <section aria-labelledby="lemmas">
      <h2 id="lemmas">Cited lemmas</h2>
      <p>These are the statements of the lemmas that the proofs cite directly, shown to outline each proof. Lean has checked them, so they need no review.</p>
      {cited}
    </section>
  </main>
</body>
</html>
"""
