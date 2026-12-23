"""Render a proof graph as a drawing and a pair of self-contained pages.

The pages work without JavaScript: every panel and catalog entry is written
into the HTML, and CSS shows the selected one. When JavaScript runs, the
viewer in assets/app.js replaces these with its interactive versions.
"""

from collections import defaultdict
from html import escape
import json
from pathlib import Path
import re
import subprocess
from textwrap import fill
from urllib.parse import quote


ASSETS = Path(__file__).resolve().parent / "assets"
# outline color, fill color, and line style of each status in the drawing
STATUS_STYLES = {
    "proved": ("#5f78a3", "#1b2636", "rounded,filled"),
    "certified": ("#8fd0e8", "#15283a", "rounded,filled"),
    "conditional": ("#e0a36b", "#2a2219", "rounded,filled,dashed"),
    "open": ("#8c99ab", "#141d2a", "rounded,filled,dashed"),
    "definition": ("#6fa58a", "#14231c", "filled"),
}
STATUS_LABELS = {"proved": "Proved", "certified": "Certified", "conditional": "Conditional", "open": "Open",
                 "definition": "Definition"}
# rules that apply only when the page runs without JavaScript
NO_SCRIPT_STYLE = (".js-only{display:none!important}.nojs-only{display:revert!important}"
                   ".graph-viewport{overflow:auto;cursor:auto}.graph-canvas{position:static}"
                   ".graph-canvas>svg{width:auto;height:auto}")


def implied_edges(graph):
    """The indices of the reference edges that a longer path of reference edges already implies, which the drawing
    leaves out; every statement's panel still lists all of its references."""
    targets = defaultdict(set)
    for edge in graph["edges"]:
        if edge["kind"] != "premise":
            targets[edge["source"]].add(edge["target"])

    def reaches(start, goal, skip):
        stack, seen = [t for t in targets[start] if t != skip], set()
        while stack:
            node = stack.pop()
            if node == goal:
                return True
            if node not in seen:
                seen.add(node)
                stack.extend(targets[node])
        return False

    return {index for index, edge in enumerate(graph["edges"])
            if edge["kind"] != "premise" and reaches(edge["source"], edge["target"], skip=edge["target"])}


def render_dot(graph):
    """The graph in the DOT language, drawn from prerequisites at the bottom to the results they prove at the top.
    A wide graph stays readable in three ways: the results that nothing else uses are spread over three rows, the
    statements without any edge are stacked in columns of three, and in a large graph every level of more than
    fifteen statements is spread over four rows and the statements without prerequisites are stacked in columns of
    six, with the definitions placed near the statements that use them rather than in one bottom row."""
    hidden = implied_edges(graph)
    drawn = [(index, edge) for index, edge in enumerate(graph["edges"]) if index not in hidden]
    sources, targets = {e["source"] for _, e in drawn}, {e["target"] for _, e in drawn}
    statements = [n for n in graph["nodes"] if n.get("kind") != "definition"]
    definitions = [n["id"] for n in graph["nodes"] if n.get("kind") == "definition"]
    results = [n["id"] for n in statements if n["id"] in targets and n["id"] not in sources]
    rise = {node_id: 1 + k % 3 for k, node_id in enumerate(results)} if len(results) > 6 else {}
    alone = [n["id"] for n in statements if n["id"] not in sources and n["id"] not in targets]
    starts = [n["id"] for n in graph["nodes"] if n["id"] not in targets]
    large = len(starts) > 12
    if large:
        # the level of a statement is the length of the longest drawn path that ends at it
        before = defaultdict(list)
        for _, e in drawn:
            before[e["target"]].append(e["source"])
        level = {}

        def depth(node_id):
            stack = [node_id]
            while stack:
                top = stack[-1]
                pending = [p for p in before[top] if p not in level]
                if pending:
                    stack.extend(pending)
                    continue
                stack.pop()
                level[top] = 1 + max((level[p] for p in before[top]), default=-1)
            return level[node_id]

        rows = defaultdict(list)
        for n in graph["nodes"]:
            rows[depth(n["id"])].append(n["id"])
        for members in rows.values():
            if len(members) > 15:
                for k, node_id in enumerate(members):
                    rise[node_id] = max(rise.get(node_id, 1), 1 + k % 4)
    lines = [
        'digraph "proof_graph" {',
        '  graph [rankdir=BT, bgcolor="transparent", pad="0.4", nodesep="0.3", ranksep="0.6"]',
        '  node [shape=box, fontname="DejaVu Sans", fontsize=10, margin="0.14,0.11", fontcolor="#e3eaf4", penwidth=1.3]',
        '  edge [color="#5b6f8c", arrowsize=0.6, penwidth=1.1]',
    ]
    for node in graph["nodes"]:
        status = node["status"]
        label = fill(node["title"], width=22)
        if status not in ("proved", "definition"):
            label += f"\n[{status.upper()}]"
        color, background, style = STATUS_STYLES[status]
        attributes = {"label": label, "id": node["id"], "href": f"#node-{node['id']}", "tooltip": node["title"],
                      "color": color, "fillcolor": background, "style": style}
        attributes = ", ".join(f"{key}={json.dumps(value, ensure_ascii=False)}" for key, value in attributes.items())
        lines.append(f'  {json.dumps(node["id"])} [{attributes}]')
    for index, edge in drawn:
        style = {"premise": ', style=dashed, color="#e0a36b"',
                 "definition": ', style=dotted, color="#6fa58a80", penwidth=0.9, arrowsize=0.45'}.get(edge["kind"], "")
        if rise.get(edge["target"], 1) > 1:
            style += f', minlen={rise[edge["target"]]}'
        lines.append(f'  {json.dumps(edge["source"])} -> {json.dumps(edge["target"])} '
                     f'[id="edge-{index}", href="#path-{index}"{style}]')
    # the definitions that use no other listed definition form the bottom row of a small graph
    base = [d for d in definitions if not any(e["target"] == d for _, e in drawn)]
    if base and not large:
        lines.append("  { rank=min; " + "; ".join(json.dumps(d) for d in base) + " }")
    stacked, height = (starts, 6) if large else (alone, 3)
    for start in range(0, len(stacked), height):
        column = stacked[start:start + height]
        lines += [f'  {json.dumps(a)} -> {json.dumps(b)} [style=invis]' for a, b in zip(column, column[1:])]
    return "\n".join([*lines, "}", ""])


def catalog_href(name):
    return "statements.html#decl-" + quote(name, safe="")


def declaration_list(graph, names):
    items = []
    for name in names:
        entry = graph["declarations"].get(name) or graph["lemmas"].get(name)
        note = f'<span class="note">{escape(entry["kind"])} · {escape(entry["module"] or "")}</span>' if entry else ""
        label = escape(entry["display_name"] if entry else name)
        items.append(f'<li><a href="{catalog_href(name)}"><code>{label}</code></a>{note}</li>')
    return f'<ul class="dependency-list">{"".join(items)}</ul>'


def node_link(titles, node_id):
    return f'<a href="#node-{escape(node_id)}">{titles[node_id]}</a>'


def certificate_panel(certificate):
    dimacs = certificate["dimacs"]
    proof = ""
    if "proof" in certificate:
        proof = (f'<p class="small">Proof file <code>{escape(certificate["proof"]["path"])}</code>, '
                 f'SHA-256 <code>{escape(certificate["proof"]["sha256"])}</code></p>')
    return (f'<div class="status-note certified">The statement asserts that the formula '
            f'<code>{escape(certificate["formula"])}</code> is unsatisfiable, which a SAT certificate in '
            f'<code>{escape(certificate["format"])}</code> format establishes. The CNF file '
            f'<code>{escape(dimacs["path"])}</code> has the same {dimacs["clauses"]} clauses over '
            f'{dimacs["variables"]} variables.</div>'
            f'<p class="small">CNF SHA-256 <code>{escape(dimacs["sha256"])}</code></p>{proof}')


def node_panel(graph, node, titles, incoming, outgoing, default):
    """The panel for one node, as the interactive viewer draws it."""
    node_id = node["id"]
    statement = graph["declarations"].get(node["statement_declaration"] or "")
    links = []
    if statement and statement["url"]:
        links.append(f'<a href="{escape(statement["url"])}">Lean source ↗</a>')
    for source in node["sources"]:
        label = escape(source["label"])
        links.append(f'<a href="{escape(source["url"])}">{label} ↗</a>' if "url" in source else f"<span>{label}</span>")
    if node["statement_declaration"]:
        links.append(f'<a href="{catalog_href(node["statement_declaration"])}">Catalog entry ↗</a>')
    notes = []
    if node["status"] == "open":
        notes.append('<div class="status-note">No proof is recorded for this statement.</div>')
    if node.get("open_premises"):
        notes.append(f'<div class="status-note">Proved on the assumption of the open statements '
                     f'{", ".join(node_link(titles, p) for p in node["open_premises"])}.</div>')
    if node.get("certificates"):
        notes.append(f'<div class="status-note certified">Proved from the SAT certificates of '
                     f'{", ".join(node_link(titles, c) for c in node["certificates"])}.</div>')
    if statement and statement["source"]:
        location = escape(statement["module"] or "") + (f":{statement['line']}" if statement["line"] else "")
        heading = "Definition" if node.get("kind") == "definition" else "Statement"
        text = (f'<p class="detail-code-label">{heading} · {location}</p>'
                f'<pre class="statement-pre"><code>{escape(statement["source"])}</code></pre>'
                f'<details><summary>Statement as Lean elaborates it</summary>'
                f'<pre class="statement-pre"><code>{escape(node["statement_type"])}</code></pre></details>')
    else:
        text = (f'<p class="detail-code-label">Statement</p>'
                f'<pre class="statement-pre"><code>{escape(node["statement_type"])}</code></pre>')
    parts = [
        f'<article class="nojs-panel{" default" if default else ""}" id="node-{escape(node_id)}">',
        f'<h2>{titles[node_id]}</h2><p class="lean-name">{escape(node["statement"])}</p>',
        f'<div class="badges"><span class="badge status-{node["status"]}">{STATUS_LABELS[node["status"]]}</span>'
        + "".join(f'<span class="badge">{escape(c)}</span>' for c in node["catalogue"]) + "</div>",
        f'<div class="source-links">{"".join(links)}</div>', *notes, node.get("informal_html") or "", text,
    ]
    if node["witness"] and node["witness"] != node["statement"]:
        parts.append(f'<p class="small">Proof <code>{escape(node["witness"])}</code> in '
                     f'<code>{escape(node["witness_module"])}</code></p>')
    if node["certificate"]:
        parts.append(certificate_panel(node["certificate"]))
    if node["hypotheses"]:
        parts.append(f'<h3>Ordinary hypotheses ({len(node["hypotheses"])})</h3><ul class="dependency-list">'
                     + "".join(f"<li><code>{escape(h)}</code></li>" for h in node["hypotheses"]) + "</ul>")
    if incoming[node_id]:
        items = []
        for source, index, kind in incoming[node_id]:
            extra = ('<span class="note">assumed in a hypothesis</span>' if kind == "premise"
                     else f' <a class="small" href="#path-{index}">path</a>')
            items.append(f"<li>{node_link(titles, source)}{extra}</li>")
        parts.append(f'<h3>Uses ({len(items)})</h3><ul class="dependency-list">{"".join(items)}</ul>')
    if outgoing[node_id]:
        users = sorted({target for target, _, _ in outgoing[node_id]}, key=list(titles).index)
        parts.append(f'<h3>Used by ({len(users)})</h3><ul class="dependency-list">'
                     + "".join(f"<li>{node_link(titles, u)}</li>" for u in users) + "</ul>")
    if node["review_declarations"]:
        parts.append(f'<h3>Declarations to review ({len(node["review_declarations"])})</h3>'
                     + declaration_list(graph, node["review_declarations"]))
    if node["lemmas"]:
        parts.append(f'<details><summary>Lemmas cited in the proof ({len(node["lemmas"])})</summary>'
                     + declaration_list(graph, node["lemmas"]) + "</details>")
    parts.append(f'<p class="small">Axioms: <code>{escape(", ".join(node["axioms"]) or "none")}</code></p>')
    parts.append(f'<p class="small">Statement fingerprint <code>{escape(node["statement_sha256"])}</code></p>')
    return "".join([*parts, "</article>"])


def edge_panel(edge, index, titles):
    premise = edge["kind"] == "premise"
    explanation = ("The dependent statement assumes this statement in a hypothesis, so the edge supplies no proof of it."
                   if premise else "References in the compiled proof, from the dependent proof to its prerequisite:")
    steps = "".join(f'<div class="path-step">{escape(name)}</div>' for name in edge.get("path", []))
    return (f'<article class="nojs-panel" id="path-{index}"><h2>{"Assumed statement" if premise else "Dependency path"}</h2>'
            f'<p>{node_link(titles, edge["source"])} → {node_link(titles, edge["target"])}</p>'
            f"<p>{explanation}</p><div>{steps}</div></article>")


def selection_style(graph, incoming, outgoing):
    """CSS that marks the selected node, what it uses, and what uses it, without JavaScript."""
    scope = ".graph-workspace:has(.nojs-panel)"
    selected, uses, users, edges = [], [], [], []

    def mark(state, node_id):
        selected.append(f'{state} g.node[id="{node_id}"] :is(path,polygon)')
        uses.extend(f'{state} g.node[id="{source}"] :is(path,polygon)' for source, _, _ in incoming[node_id])
        users.extend(f'{state} g.node[id="{target}"] :is(path,polygon)' for target, _, _ in outgoing[node_id])
        edges.extend(f'{state} g.edge[id="edge-{index}"] path'
                     for _, index, _ in [*incoming[node_id], *outgoing[node_id]])

    for node in graph["nodes"]:
        mark(f'{scope}:has([id="node-{node["id"]}"]:target)', node["id"])
    mark(f"{scope}:not(:has(.nojs-panel:target))", graph["nodes"][0]["id"])
    for index in range(len(graph["edges"])):
        edges.append(f'{scope}:has([id="path-{index}"]:target) g.edge[id="edge-{index}"] path')
    rules = [
        (selected, "fill:#3a3322;stroke:var(--select);stroke-width:2.6"),
        (uses, "fill:#143328;stroke:var(--uses);stroke-width:2"),
        (users, "fill:#182c3a;stroke:var(--used-by);stroke-width:2"),
        (edges, "stroke:var(--heading);stroke-width:2"),
    ]
    return "\n".join(f"{','.join(selectors)}{{{declarations}}}" for selectors, declarations in rules if selectors)


def page(graph, kind, body, style=""):
    """Wrap a page body in the Open TANUKI header and the footer."""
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
<meta name="theme-color" content="#101824">
<title>{name} · {title} | Open TANUKI</title>
<link rel="icon" href="assets/opentanuki.png" type="image/png">
<link rel="stylesheet" href="assets/style.css">
<noscript><style>{NO_SCRIPT_STYLE}</style></noscript>{f"<style>{style}</style>" if style else ""}
</head>
<body data-page="{kind}">
<a class="skip-link" href="#main">Skip to content</a>
<header class="site-header"><div class="brand"><img src="assets/opentanuki.png" alt="" width="36" height="36"><span class="brand-wordmark">Open TANUKI</span></div><nav class="site-nav" aria-label="Proof graph pages">{navigation}</nav></header>
{body}
<footer class="proof-meta"><span>{title}</span><span>Lean {lean} · <a href="dependency_graph.json">Graph data</a></span></footer>
<script src="assets/data.js"></script>
<script src="assets/app.js"></script>
</body>
</html>
"""


def graph_page(graph, svg):
    title = escape(graph["title"])
    titles = {node["id"]: escape(node["title"]) for node in graph["nodes"]}
    incoming, outgoing = defaultdict(list), defaultdict(list)
    for index, edge in enumerate(graph["edges"]):
        incoming[edge["target"]].append((edge["source"], index, edge["kind"]))
        outgoing[edge["source"]].append((edge["target"], index, edge["kind"]))
    panels = "".join(node_panel(graph, node, titles, incoming, outgoing, default=position == 0)
                     for position, node in enumerate(graph["nodes"]))
    panels += "".join(edge_panel(edge, index, titles) for index, edge in enumerate(graph["edges"]))
    count = f'{len(graph["nodes"])} statements / {len(graph["edges"])} edges'
    return page(graph, "graph", f"""<main id="main" class="graph-page">
<div class="graph-heading"><h1>{title}</h1><p>Prerequisite → dependent statement</p></div>
<div class="graph-toolbar"><label class="search-field js-only"><span aria-hidden="true">⌕</span><input id="graph-search" type="search" placeholder="Find a statement…" aria-label="Find a statement"></label><span id="graph-count" class="toolbar-count">{count}</span><div class="zoom-controls js-only" role="group" aria-label="Graph view"><button id="zoom-out" title="Zoom out" aria-label="Zoom out">−</button><button id="zoom-in" title="Zoom in" aria-label="Zoom in">+</button><button id="fit-graph">Fit graph</button><button id="focus-node">Focus selected</button></div></div>
<div class="graph-workspace"><section id="graph-viewport" class="graph-viewport" aria-label="Interactive proof graph"><div class="graph-canvas">{svg[svg.index("<svg"):]}</div><div class="graph-legend"><span class="legend-selected"></span> Selected <span class="legend-uses"></span> Uses <span class="legend-used-by"></span> Used by <span class="legend-premise"></span> Assumed</div><div class="graph-instructions"><span class="js-only">Drag to pan · scroll to zoom · Tab to select a statement</span><span class="nojs-only">Scroll to move around · select a statement or an edge</span></div><div id="graph-message" class="graph-message" role="status" aria-live="polite"></div></section><aside id="graph-detail" class="graph-detail" aria-label="Selected statement">{panels}</aside></div>
<div class="graph-bottom"><span>Solid edges follow references in the compiled proofs, dashed edges mark statements assumed in a hypothesis, and dotted edges lead from a definition to the statements that use it. A reference that a longer path already implies is not drawn, and each statement's panel lists all of its references.</span><span><a href="dependency_graph.svg">SVG ↗</a><a href="dependency_graph.dot">DOT ↗</a><a href="dependency_graph.json">JSON ↗</a></span></div>
</main>""", style=selection_style(graph, incoming, outgoing))


def catalog_card(graph, entry, group, used_in):
    """A catalog entry with its full contents, as shown without JavaScript."""
    location = escape(entry["module"] or "") + (f":{entry['line']}" if entry["line"] else "")
    parts = [
        f'<article class="catalog-card catalog-static" id="decl-{escape(entry["name"])}">',
        f'<div class="catalog-card-title"><strong>{escape(entry["display_name"])}</strong></div>',
        f'<div class="badges"><span class="badge">{escape(entry["kind"])}{" (private)" if entry["private"] else ""}</span>'
        f'<span class="badge">{"To review" if group == "review" else "Cited lemma"}</span></div>',
        f'<p class="card-file">{location}</p>',
    ]
    if entry["url"]:
        parts.append(f'<div class="source-links"><a href="{escape(entry["url"])}">Lean source ↗</a></div>')
    if entry["source"]:
        parts.append(f'<pre class="statement-pre"><code>{escape(entry["source"])}</code></pre>')
    else:
        if entry["doc"]:
            parts.append(f'<p class="card-doc">{escape(entry["doc"].strip())}</p>')
        parts.append(f'<pre class="statement-pre"><code>{escape(entry["signature"])}</code></pre>')
    if entry.get("sha256"):
        parts.append(f'<p class="card-file">Fingerprint {escape(entry["sha256"])}</p>')
    if used_in.get(entry["name"]):
        heading = "Reviewed for" if group == "review" else "Cited by"
        parts.append(f'<h3>{heading}</h3><ul class="dependency-list">'
                     + "".join(f'<li><a href="index.html#node-{escape(n["id"])}">{escape(n["title"])}</a></li>'
                               for n in used_in[entry["name"]]) + "</ul>")
    if entry.get("uses"):
        parts.append(f'<h3>Uses ({len(entry["uses"])})</h3>' + declaration_list(graph, entry["uses"]))
    if entry.get("used_by"):
        parts.append(f'<details><summary>Used by ({len(entry["used_by"])})</summary>'
                     + declaration_list(graph, entry["used_by"]) + "</details>")
    if entry.get("external"):
        parts.append(f'<details><summary>Library declarations used ({len(entry["external"])})</summary>'
                     '<ul class="dependency-list">'
                     + "".join(f'<li><code>{escape(x["name"])}</code><span class="note">{escape(x["origin"])}</span></li>'
                               for x in entry["external"]) + "</ul></details>")
    return "".join([*parts, "</article>"])


def catalog_page(graph):
    used_in = defaultdict(list)
    for node in graph["nodes"]:
        for name in [*node["review_declarations"], *node["lemmas"]]:
            used_in[name].append(node)

    def ordered(entries):
        return sorted(entries, key=lambda e: (e["module"] or "", e["line"] or 0, e["name"]))

    reviewed = ordered(graph["declarations"].values())
    cited = ordered(e for e in graph["lemmas"].values() if e["name"] not in graph["declarations"])
    sections = (f'<section class="catalog-section"><h2>Declarations to review ({len(reviewed)})</h2>'
                + "".join(catalog_card(graph, e, "review", used_in) for e in reviewed) + "</section>"
                + f'<section class="catalog-section"><h2>Cited lemmas ({len(cited)})</h2>'
                + "".join(catalog_card(graph, e, "lemma", used_in) for e in cited) + "</section>")
    count = f"{len(reviewed) + len(cited)} declarations"
    return page(graph, "catalog", f"""<main id="main" class="catalog-page">
<div class="catalog-heading"><div><h1>Statement catalog</h1><p>The declarations to review are everything that the statements of this graph depend on, as written in the source. The cited lemmas are the lemmas that the proofs cite directly, shown without their proofs.</p></div><a href="dependency_graph.json">Graph JSON ↗</a></div>
<div class="catalog-tools js-only"><label class="search-field"><span aria-hidden="true">⌕</span><input id="catalog-search" type="search" placeholder="Search names, documentation, or statements…" aria-label="Search the catalog"></label><label><span class="sr-only">Catalog scope</span><select id="catalog-scope"><option value="review">Declarations to review</option><option value="lemma">Cited lemmas</option><option value="all">All declarations</option></select></label></div>
<div class="catalog-summary"><span id="catalog-count" role="status" aria-live="polite">{count}</span><button id="clear-filters" class="text-button js-only">Clear filters</button></div>
<div id="catalog-list">{sections}</div>
</main>""")


def data_script(graph):
    keys = ("title", "nodes", "edges", "declarations", "lemmas")
    payload = json.dumps({key: graph[key] for key in keys}, ensure_ascii=False, sort_keys=True)
    return "window.PROOF_GRAPH = " + payload.replace("</", "<\\/") + ";\n"


KATEX = Path(__file__).resolve().parent / "katex.cjs"
INLINE_MATH = re.compile(r"\$([^$]+)\$")
NUMBERED = re.compile(r"^(Theorem|Lemma|Proposition|Corollary|Definition|Remark)\s+([^:]+?)(?::\s*(.+))?$")


def word_label(title):
    """The label that opens a statement in words: the number and name of a numbered result, such as Lemma A.7
    (Transport of the base case), and otherwise Theorem followed by the title."""
    m = NUMBERED.match(title)
    if m:
        return f"<strong>{escape(m[1] + ' ' + m[2])}</strong>" + (f" ({escape(m[3])})" if m[3] else "") + "."
    return f"<strong>Theorem</strong> ({escape(title)})."


def statements_in_words(graph):
    """The statement in words of each node that has one, as HTML, with its formulas typeset as MathML by KaTeX in
    one run."""
    texts = {node["id"]: " ".join(node["informal"].split()) for node in graph["nodes"] if node.get("informal")}
    if not texts:
        return {}
    formulas = [{"tex": m[1].strip(), "display": False} for text in texts.values() for m in INLINE_MATH.finditer(text)]
    run = subprocess.run(["node", str(KATEX)], input=json.dumps(formulas), capture_output=True, text=True)
    if run.returncode:
        raise SystemExit(run.stderr or "KaTeX failed; run npm install in the proof-graph directory")
    rendered = iter(json.loads(run.stdout))
    result = {}
    titles = {node["id"]: node["title"] for node in graph["nodes"]}
    kinds = {node["id"]: node.get("kind") for node in graph["nodes"]}
    for node_id, text in texts.items():
        parts, last = [], 0
        for m in INLINE_MATH.finditer(text):
            parts += [escape(text[last:m.start()]), next(rendered)]
            last = m.end()
        parts.append(escape(text[last:]))
        label = (f"<strong>Definition</strong> ({escape(titles[node_id])})." if kinds[node_id] == "definition"
                 else word_label(titles[node_id]))
        result[node_id] = f'<p class="informal">{label} {"".join(parts)}</p>'
    return result


def render_site(graph, svg):
    """Return the pages and assets of the site, keyed by their paths."""
    words = statements_in_words(graph)
    graph = dict(graph, nodes=[dict(node, informal_html=words.get(node["id"])) for node in graph["nodes"]])
    return {
        "index.html": graph_page(graph, svg),
        "statements.html": catalog_page(graph),
        "assets/data.js": data_script(graph),
        "assets/app.js": (ASSETS / "app.js").read_text(encoding="utf-8"),
        "assets/style.css": (ASSETS / "style.css").read_text(encoding="utf-8"),
        "assets/opentanuki.png": (ASSETS / "opentanuki.png").read_bytes(),
        "assets/star-chart.jpg": (ASSETS / "star-chart.jpg").read_bytes(),
    }
