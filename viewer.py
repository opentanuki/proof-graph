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
        claim_id = node["id"]
        status = node["status"]
        label = fill(node["title"], width=29)
        if status != "proved":
            label += "\n" + status.capitalize()
        background, border = colors[status]
        attributes = {
            "label": label,
            "href": f"dependency_graph.html#claim-{claim_id}",
            "tooltip": f"{node['title']} ({status})",
            "style": "rounded,filled,dashed" if status == "open" else "rounded,filled",
            "fillcolor": background,
            "color": border,
        }
        attributes = ", ".join(f"{key}={json.dumps(value, ensure_ascii=False)}" for key, value in attributes.items())
        lines.append(f'  "{claim_id}" [{attributes}]')
    for edge in graph["edges"]:
        style = ' [style=dashed, color="#966919"]' if edge["kind"] == "premise" else ""
        lines.append(f'  "{edge["source"]}" -> "{edge["target"]}"{style}')
    return "\n".join([*lines, "}", ""])


def render_claim(node, incoming, titles):
    claim_id = node["id"]
    status = node["status"]
    title = escape(node["title"])
    statement_name = escape(node["statement"])
    statement_module = escape(node["statement_module"])
    parts = [
        f'<article id="claim-{claim_id}" class="claim">',
        f'<header><h3>{title}</h3><span class="status {status}">{status.capitalize()}</span></header>',
        f'<p><code>{statement_name}</code> <small>in <code>{statement_module}</code></small></p>',
        f'<pre>{escape(node["statement_type"])}</pre>',
    ]
    if node["witness"]:
        witness = escape(node["witness"])
        module = escape(node["witness_module"])
        parts.append(f'<p>Witness <code>{witness}</code> <small>in <code>{module}</code></small></p>')
        parts.append(f'<details><summary>Compiled witness type</summary><pre>{escape(node["witness_type"])}</pre></details>')
    if node["axioms"]:
        axioms = ", ".join(f"<code>{escape(axiom)}</code>" for axiom in node["axioms"])
        parts.append(f"<p>Axioms {axioms}</p>")
    if node.get("catalogue_ids"):
        ids = ", ".join(f"<code>{escape(record)}</code>" for record in node["catalogue_ids"])
        parts.append(f"<p>Open TANUKI catalogue {ids}</p>")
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
            link = f'<a href="#claim-{source}">{titles[source]}</a>'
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
    claims = "\n".join(render_claim(node, incoming[node["id"]], titles) for node in graph["nodes"])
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
      <p>{len(titles)} claims · {len(graph['edges'])} edges · Lean {lean_version}</p>
      <nav aria-label="Graph exports">
        <a href="#claims">Claims</a>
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
    <section aria-labelledby="claims">
      <h2 id="claims">Claims</h2>
      {claims}
    </section>
  </main>
</body>
</html>
"""
