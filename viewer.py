"""Render a proof graph as a drawing and a pair of self-contained pages."""

from html import escape
import json
from pathlib import Path
from textwrap import fill


ASSETS = Path(__file__).resolve().parent / "assets"
# outline color, fill color, and line style of each status in the drawing
STATUS_STYLES = {
    "proved": ("#6f53a3", "#1c1329", "rounded,filled"),
    "certified": ("#8fd0e8", "#14202a", "rounded,filled"),
    "conditional": ("#e8bd6a", "#231b12", "rounded,filled,dashed"),
    "open": ("#a49bb3", "#150e20", "rounded,filled,dashed"),
}


def render_dot(graph):
    lines = [
        'digraph "proof_graph" {',
        '  graph [rankdir=BT, bgcolor="transparent", pad="0.4", nodesep="0.3", ranksep="0.6"]',
        '  node [shape=box, fontname="DejaVu Sans", fontsize=10, margin="0.14,0.11", fontcolor="#e6dcf7", penwidth=1.3]',
        '  edge [color="#7d6a9e", arrowsize=0.6, penwidth=1.1]',
    ]
    for node in graph["nodes"]:
        status = node["status"]
        label = fill(node["title"], width=30)
        if status != "proved":
            label += f"\n[{status.upper()}]"
        color, background, style = STATUS_STYLES[status]
        attributes = {"label": label, "id": node["id"], "tooltip": node["title"],
                      "color": color, "fillcolor": background, "style": style}
        attributes = ", ".join(f"{key}={json.dumps(value, ensure_ascii=False)}" for key, value in attributes.items())
        lines.append(f'  {json.dumps(node["id"])} [{attributes}]')
    for index, edge in enumerate(graph["edges"]):
        style = ', style=dashed, color="#e8bd6a"' if edge["kind"] == "premise" else ""
        lines.append(f'  {json.dumps(edge["source"])} -> {json.dumps(edge["target"])} [id="edge-{index}"{style}]')
    return "\n".join([*lines, "}", ""])


def page(graph, kind, body):
    """Wrap a page body in the Open TANUKI header, the proof navigation, and the footer."""
    title = escape(graph["title"])
    current = ' aria-current="page"'
    navigation = "".join(
        f'<a href="{target}"{current if kind == key else ""}>{label}</a>'
        for key, target, label in (("graph", "index.html", "Dependency graph"),
                                   ("catalog", "statements.html", "Statement catalog")))
    name = "Dependency graph" if kind == "graph" else "Statement catalog"
    lean = escape(graph["build"]["lean_version"])
    return f"""<!doctype html>
<html lang="en">
<head>
<meta charset="utf-8">
<meta name="viewport" content="width=device-width, initial-scale=1">
<meta name="theme-color" content="#0b0712">
<title>{name} · {title} | Open TANUKI</title>
<link rel="icon" href="assets/opentanuki.png" type="image/png">
<link rel="stylesheet" href="assets/style.css">
</head>
<body data-page="{kind}">
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header"><div class="brand"><img src="assets/opentanuki.png" alt="" width="52" height="52"><span class="brand-wordmark">Open TANUKI</span></div></header>
<div class="proof-nav"><span class="proof-brand">Proof graph</span><nav aria-label="Proof graph pages">{navigation}</nav></div>
{body}
<footer class="proof-meta"><span>{title}</span><span>Lean {lean} · <a href="dependency_graph.json">Graph data</a></span></footer>
<script src="assets/data.js"></script>
<script src="assets/app.js"></script>
</body>
</html>
"""


def graph_page(graph, svg):
    title = escape(graph["title"])
    return page(graph, "graph", f"""<main id="main" class="graph-page">
<div class="graph-heading"><h1>{title}</h1><p>Prerequisite → dependent statement</p></div>
<div class="graph-toolbar"><label class="search-field"><span aria-hidden="true">⌕</span><input id="graph-search" type="search" placeholder="Find a statement…" aria-label="Find a statement"></label><span id="graph-count" class="toolbar-count"></span><div class="zoom-controls" role="group" aria-label="Graph view"><button id="zoom-out" title="Zoom out" aria-label="Zoom out">−</button><button id="zoom-in" title="Zoom in" aria-label="Zoom in">+</button><button id="fit-graph">Fit graph</button><button id="focus-node">Focus selected</button></div></div>
<div class="graph-workspace"><section id="graph-viewport" class="graph-viewport" aria-label="Interactive proof graph"><div class="graph-canvas">{svg[svg.index("<svg"):]}</div><div class="graph-legend"><span class="legend-selected"></span> Selected <span class="legend-uses"></span> Uses <span class="legend-used-by"></span> Used by <span class="legend-premise"></span> Assumed</div><div class="graph-instructions">Drag to pan · scroll to zoom · Tab to select a statement</div><div id="graph-message" class="graph-message" role="status" aria-live="polite"></div></section><aside id="graph-detail" class="graph-detail" aria-label="Selected statement"><p class="empty-state">Select a statement.</p></aside></div>
<div class="graph-bottom"><span>Solid edges follow references in the compiled proofs, and dashed edges mark statements assumed in a hypothesis.</span><span><a href="dependency_graph.svg">SVG ↗</a><a href="dependency_graph.dot">DOT ↗</a><a href="dependency_graph.json">JSON ↗</a></span></div>
<noscript><p>The interactive graph needs JavaScript. Use the <a href="dependency_graph.svg">drawing</a> and the <a href="dependency_graph.json">graph data</a> instead.</p></noscript>
</main>""")


def catalog_page(graph):
    return page(graph, "catalog", """<main id="main" class="catalog-page">
<div class="catalog-heading"><div><h1>Statement catalog</h1><p>The declarations to review are everything that the statements of this graph depend on, as written in the source. The cited lemmas are the lemmas that the proofs cite directly, shown without their proofs.</p></div><a href="dependency_graph.json">Graph JSON ↗</a></div>
<div class="catalog-tools"><label class="search-field"><span aria-hidden="true">⌕</span><input id="catalog-search" type="search" placeholder="Search names, documentation, or statements…" aria-label="Search the catalog"></label><label><span class="sr-only">Catalog scope</span><select id="catalog-scope"><option value="review">Declarations to review</option><option value="lemma">Cited lemmas</option><option value="all">All declarations</option></select></label></div>
<div class="catalog-summary"><span id="catalog-count" role="status" aria-live="polite"></span><button id="clear-filters" class="text-button">Clear filters</button></div>
<div id="catalog-list"></div>
<noscript><p>The catalog needs JavaScript. The <a href="dependency_graph.json">graph data</a> contains every declaration.</p></noscript>
</main>""")


def data_script(graph):
    keys = ("title", "nodes", "edges", "declarations", "lemmas")
    payload = json.dumps({key: graph[key] for key in keys}, ensure_ascii=False, sort_keys=True)
    return "window.PROOF_GRAPH = " + payload.replace("</", "<\\/") + ";\n"


def render_site(graph, svg):
    """Return the pages and assets of the site, keyed by their paths."""
    return {
        "index.html": graph_page(graph, svg),
        "statements.html": catalog_page(graph),
        "assets/data.js": data_script(graph),
        "assets/app.js": (ASSETS / "app.js").read_text(encoding="utf-8"),
        "assets/style.css": (ASSETS / "style.css").read_text(encoding="utf-8"),
        "assets/opentanuki.png": (ASSETS / "opentanuki.png").read_bytes(),
    }
