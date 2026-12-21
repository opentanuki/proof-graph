"""Render the portable graph and its declaration details for offline viewing."""

from collections import defaultdict
from html import escape
import json
from pathlib import Path
from textwrap import fill


def render_dot(graph):
    lines = [
        'digraph "proof_graph" {',
        '  graph [rankdir=LR, bgcolor="transparent", nodesep=0.35, ranksep=0.65, pad=0.15]',
        '  node [shape=box, fontname="sans-serif", margin="0.18,0.12"]',
        '  edge [color="#526174", arrowsize=0.72]',
    ]
    colors = {"proved": ("#e8f4ed", "#44815e"), "conditional": ("#fff3d9", "#966919"), "open": ("#f4f5f8", "#66758a")}
    for node in graph["nodes"]:
        node_id = node["id"]
        status = node["status"]
        label = fill(node["title"], width=29)
        if status != "proved":
            label += "\n" + status.capitalize()
        background, border = colors[status]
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


def render_node(node, incoming, titles):
    node_id = node["id"]
    status = node["status"]
    title = escape(node["title"])
    statement_name = escape(node["statement"])
    statement_module = escape(node["statement_module"])
    parts = [
        f'<article id="node-{node_id}" class="statement">',
        f'<header><h3>{title}</h3><span class="status {status}">{status.capitalize()}</span></header>',
        f'<p><code>{statement_name}</code> <small>in <code>{statement_module}</code></small></p>',
        f'<pre>{escape(node["statement_type"])}</pre>',
        f'<p><small>Statement fingerprint <code>{escape(node["statement_sha256"])}</code></small></p>',
    ]
    if node.get("open_premises"):
        links = ", ".join(f'<a href="#node-{premise}">{titles[premise]}</a>' for premise in node["open_premises"])
        parts.append(f"<p>Conditional on the open statement nodes {links}</p>")
    if node["hypotheses"]:
        names = ", ".join(f"<code>{escape(name)}</code>" for name in node["hypotheses"])
        parts.append(f"<p>Ordinary hypotheses {names}</p>")
    if node["witness"]:
        witness = escape(node["witness"])
        module = escape(node["witness_module"])
        parts.append(f'<p>Witness <code>{witness}</code> <small>in <code>{module}</code></small></p>')
        parts.append(f'<details><summary>Compiled witness type</summary><pre>{escape(node["witness_type"])}</pre></details>')
    if node["axioms"]:
        axioms = ", ".join(f"<code>{escape(axiom)}</code>" for axiom in node["axioms"])
        parts.append(f"<p>Axioms {axioms}</p>")
    if node["catalogue"]:
        records = ", ".join(f"{kind} <code>{escape(record)}</code>"
                            for target in node["catalogue"] for kind, record in target.items())
        parts.append(f"<p>Open TANUKI {records}</p>")
    if node.get("sources"):
        parts.append("<ul aria-label=\"Sources\">")
        for source in node["sources"]:
            label = escape(source["label"])
            if "url" in source:
                label = f'<a href="{escape(source["url"])}">{label}</a>'
            parts.append(f"<li>{label}</li>")
        parts.append("</ul>")
    if incoming:
        parts.append("<h4>Dependencies</h4><ul>")
        for edge in incoming:
            source = edge["source"]
            link = f'<a href="#node-{source}">{titles[source]}</a>'
            if edge["kind"] == "premise":
                parts.append(f"<li>{link} <small>mentioned in a hypothesis</small></li>")
            else:
                steps = "".join(f'<li><code>{escape(name)}</code></li>' for name in edge["path"])
                parts.append(f"<li>{link}<details><summary>Compiled reference path</summary><ol>{steps}</ol></details></li>")
        parts.append("</ul>")
    return "\n".join([*parts, "</article>"])


def render_html(graph, svg):
    titles = {node["id"]: escape(node["title"]) for node in graph["nodes"]}
    incoming = defaultdict(list)
    for edge in graph["edges"]:
        incoming[edge["target"]].append(edge)
    statements = "\n".join(render_node(node, incoming[node["id"]], titles) for node in graph["nodes"])
    title = escape(graph["title"])
    lean_version = escape(graph["build"]["lean_version"])
    verification = ""
    if "catalogue" in graph:
        verification = f' · Open TANUKI verification <code>{escape(graph["catalogue"]["verification"])}</code>'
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
      <p>{len(titles)} statement nodes · {len(graph['edges'])} edges · Lean {lean_version}{verification}</p>
      <nav aria-label="Graph exports">
        <a href="#nodes">Statement nodes</a>
        <a href="dependency_graph.json">JSON</a>
        <a href="dependency_graph.dot">DOT</a>
        <a href="dependency_graph.svg">SVG</a>
      </nav>
    </header>
    <section aria-labelledby="graph-title">
      <h2 id="graph-title">Dependency graph</h2>
      <p>Arrows point from prerequisite to dependent. Dashed arrows mark references in hypotheses.</p>
      <div class="diagram" role="region" aria-label="Proof graph" tabindex="0">{diagram}</div>
    </section>
    <section aria-labelledby="nodes">
      <h2 id="nodes">Statement nodes</h2>
      {statements}
    </section>
  </main>
</body>
</html>
"""
