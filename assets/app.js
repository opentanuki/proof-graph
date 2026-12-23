/* Offline, dependency-free views of a proof graph, after the TANUKI-CD machine-proofs viewer. */
"use strict";
(() => {
  const data = window.PROOF_GRAPH;
  if (!data) return;
  const nodes = data.nodes, declarations = data.declarations, lemmas = data.lemmas;
  const byId = Object.fromEntries(nodes.map(n => [n.id, n]));
  const $ = s => document.querySelector(s);
  const esc = s => String(s ?? "").replace(/[&<>"']/g, c => ({"&": "&amp;", "<": "&lt;", ">": "&gt;", '"': "&quot;", "'": "&#39;"}[c]));
  const md = s => esc(s).replace(/`([^`]+)`/g, "<code>$1</code>");
  // the same fragments select a node or declaration with or without JavaScript
  const fragment = prefix => location.hash.startsWith("#" + prefix) ? decodeURIComponent(location.hash.slice(prefix.length + 1)) : null;
  // pages opened from disk may refuse history updates, which only affect the address bar
  const setHash = (prefix, value) => { try { history.replaceState(null, "", "#" + prefix + encodeURIComponent(value)); } catch (error) {} };
  const catalogLink = name => `statements.html#decl-${encodeURIComponent(name)}`;
  const entry = name => declarations[name] || lemmas[name];
  const statusLabel = s => ({proved: "Proved", certified: "Certified", conditional: "Conditional", open: "Open", definition: "Definition"}[s] || s);
  const statusBadge = s => `<span class="badge status-${esc(s)}">${esc(statusLabel(s))}</span>`;

  function declarationList(names) {
    return `<ul class="dependency-list">${names.map(name => {
      const e = entry(name);
      return `<li><a href="${catalogLink(name)}"><code>${esc(e ? e.display_name : name)}</code></a>${e ? `<span class="note">${esc(e.kind)}${e.module ? " · " + esc(e.module) : ""}</span>` : ""}</li>`;
    }).join("")}</ul>`;
  }

  function graph() {
    const viewport = $("#graph-viewport"), svg = $(".graph-canvas > svg"), panel = $("#graph-detail"), search = $("#graph-search");
    const graphGroup = svg.querySelector("g.graph");
    const base = svg.getAttribute("viewBox").split(/\s+/).map(Number);
    let box = [...base], selected = nodes[0].id, dragging = null, moved = false;
    const elements = new Map(), edgeElements = [];
    $("#graph-count").textContent = `${nodes.length} statements / ${data.edges.length} edges`;

    const applyBox = () => svg.setAttribute("viewBox", box.join(" "));
    const fit = () => { box = [...base]; applyBox(); };
    function point(x, y) {
      const p = svg.createSVGPoint(); p.x = x; p.y = y;
      return p.matrixTransform(svg.getScreenCTM().inverse());
    }
    function zoom(factor, pivot) {
      const p = pivot || {x: box[0] + box[2] / 2, y: box[1] + box[3] / 2};
      if (box[2] / factor < 70 || box[2] / factor > base[2] * 5) return;
      box = [p.x - (p.x - box[0]) / factor, p.y - (p.y - box[1]) / factor, box[2] / factor, box[3] / factor];
      applyBox();
    }
    function focus(id) {
      const element = elements.get(id);
      if (!element) return;
      const b = element.getBBox();
      const toView = p => {
        const q = svg.createSVGPoint(); q.x = p.x; q.y = p.y;
        return q.matrixTransform(graphGroup.getScreenCTM()).matrixTransform(svg.getScreenCTM().inverse());
      };
      const c = toView({x: b.x + b.width / 2, y: b.y + b.height / 2});
      const aspect = viewport.clientWidth / viewport.clientHeight;
      const width = Math.max(b.width * 4.5, 480);
      box = [c.x - width / 2, c.y - width / aspect / 2, width, width / aspect];
      applyBox();
    }
    const incoming = id => [...new Set(data.edges.filter(e => e.target === id).map(e => e.source))];
    const outgoing = id => [...new Set(data.edges.filter(e => e.source === id).map(e => e.target))];
    function highlight() {
      const before = new Set(incoming(selected)), after = new Set(outgoing(selected));
      const query = search.value.trim().toLowerCase();
      const visible = new Set();
      for (const [id, element] of elements) {
        const n = byId[id];
        const matches = !query || `${n.id} ${n.title} ${n.statement} ${n.catalogue.join(" ")}`.toLowerCase().includes(query);
        if (matches) visible.add(id);
        element.classList.toggle("selected", id === selected);
        element.classList.toggle("dependency", before.has(id));
        element.classList.toggle("user", after.has(id));
        element.classList.toggle("dimmed", !matches);
      }
      for (const {element, edge} of edgeElements) {
        element.classList.toggle("dimmed", !visible.has(edge.source) || !visible.has(edge.target));
        element.classList.toggle("highlighted", edge.source === selected || edge.target === selected);
      }
      $("#graph-message").textContent = query ? `${visible.size} matching statement${visible.size === 1 ? "" : "s"}` : "";
    }
    const nodeButtons = ids => `<ul class="dependency-list">${ids.map(id => `<li><button data-node="${esc(id)}">${esc(byId[id].title)}</button></li>`).join("")}</ul>`;
    const nodeInline = ids => ids.map(id => `<button data-node="${esc(id)}">${esc(byId[id].title)}</button>`).join(", ");
    function bind() {
      for (const button of panel.querySelectorAll("[data-node]")) button.addEventListener("click", () => { inspect(button.dataset.node); focus(button.dataset.node); });
      for (const button of panel.querySelectorAll("[data-edge]")) button.addEventListener("click", () => inspectEdge(data.edges[Number(button.dataset.edge)]));
    }
    function certificate(c) {
      const proof = c.proof ? `<p class="small">Proof file <code>${esc(c.proof.path)}</code>, SHA-256 <code>${esc(c.proof.sha256)}</code></p>` : "";
      return `<div class="status-note certified">The statement asserts that the formula <code>${esc(c.formula)}</code> is unsatisfiable, which a SAT certificate in <code>${esc(c.format)}</code> format establishes. The CNF file <code>${esc(c.dimacs.path)}</code> has the same ${c.dimacs.clauses} clauses over ${c.dimacs.variables} variables.</div><p class="small">CNF SHA-256 <code>${esc(c.dimacs.sha256)}</code></p>${proof}`;
    }
    function inspect(id, updateHash = true) {
      const n = byId[id];
      if (!n) return;
      selected = id;
      if (updateHash) setHash("node-", id);
      const statement = declarations[n.statement_declaration];
      const before = incoming(id), after = outgoing(id);
      const links = [];
      if (statement && statement.url) links.push(`<a href="${esc(statement.url)}">Lean source ↗</a>`);
      for (const s of n.sources) links.push(s.url ? `<a href="${esc(s.url)}">${esc(s.label)} ↗</a>` : `<span>${esc(s.label)}</span>`);
      if (n.statement_declaration) links.push(`<a href="${catalogLink(n.statement_declaration)}">Catalog entry ↗</a>`);
      let notes = "";
      if (n.status === "open") notes += `<div class="status-note">No proof is recorded for this statement.</div>`;
      if (n.open_premises && n.open_premises.length) notes += `<div class="status-note">Proved on the assumption of the open statements ${nodeInline(n.open_premises)}.</div>`;
      if (n.certificates && n.certificates.length) notes += `<div class="status-note certified">Proved from the SAT certificates of ${nodeInline(n.certificates)}.</div>`;
      const source = statement && statement.source
        ? `<p class="detail-code-label">${n.kind === "definition" ? "Definition" : "Statement"} · ${esc(statement.module)}${statement.line ? ":" + statement.line : ""}</p><pre class="statement-pre"><code>${esc(statement.source)}</code></pre><details><summary>Statement as Lean elaborates it</summary><pre class="statement-pre"><code>${esc(n.statement_type)}</code></pre></details>`
        : `<p class="detail-code-label">Statement</p><pre class="statement-pre"><code>${esc(n.statement_type)}</code></pre>`;
      const witness = n.witness && n.witness !== n.statement ? `<p class="small">Proof <code>${esc(n.witness)}</code> in <code>${esc(n.witness_module)}</code></p>` : "";
      const edgeIndex = (s, t) => data.edges.findIndex(e => e.source === s && e.target === t);
      panel.innerHTML = `<h2>${esc(n.title)}</h2><p class="lean-name">${esc(n.statement)}</p>
        <div class="badges">${statusBadge(n.status)}${n.catalogue.map(c => `<span class="badge">${esc(c)}</span>`).join("")}</div>
        <div class="source-links">${links.join("")}</div>${notes}${n.informal_html || ""}${source}${witness}
        ${n.certificate ? certificate(n.certificate) : ""}
        ${n.hypotheses.length ? `<h3>Ordinary hypotheses (${n.hypotheses.length})</h3><ul class="dependency-list">${n.hypotheses.map(h => `<li><code>${esc(h)}</code></li>`).join("")}</ul>` : ""}
        ${before.length ? `<h3>Uses (${before.length})</h3><ul class="dependency-list">${before.map(s => `<li><button data-node="${esc(s)}">${esc(byId[s].title)}</button>${data.edges[edgeIndex(s, id)].kind === "premise" ? '<span class="note">assumed in a hypothesis</span>' : ` <button class="small" data-edge="${edgeIndex(s, id)}">path</button>`}</li>`).join("")}</ul>` : ""}
        ${after.length ? `<h3>Used by (${after.length})</h3>${nodeButtons(after)}` : ""}
        ${n.review_declarations.length ? `<h3>Declarations to review (${n.review_declarations.length})</h3>${declarationList(n.review_declarations)}` : ""}
        ${n.lemmas.length ? `<details><summary>Lemmas cited in the proof (${n.lemmas.length})</summary>${declarationList(n.lemmas)}</details>` : ""}
        <p class="small">Axioms: <code>${esc(n.axioms.join(", ") || "none")}</code></p>
        <p class="small">Statement fingerprint <code>${esc(n.statement_sha256)}</code></p>`;
      panel.scrollTop = 0;
      bind(); highlight();
    }
    function inspectEdge(edge) {
      const premise = edge.kind === "premise";
      panel.innerHTML = `<h2>${premise ? "Assumed statement" : "Dependency path"}</h2>
        <p><button data-node="${esc(edge.source)}">${esc(byId[edge.source].title)}</button> → <button data-node="${esc(edge.target)}">${esc(byId[edge.target].title)}</button></p>
        <p>${premise ? "The dependent statement assumes this statement in a hypothesis, so the edge supplies no proof of it." : "References in the compiled proof, from the dependent proof to its prerequisite:"}</p>
        <div>${(edge.path || []).map(name => `<div class="path-step">${esc(name)}</div>`).join("")}</div>`;
      panel.scrollTop = 0;
      bind();
    }
    for (const element of svg.querySelectorAll("g.node")) {
      const id = element.querySelector("title")?.textContent;
      if (!byId[id]) continue;
      elements.set(id, element);
      element.setAttribute("tabindex", "0"); element.setAttribute("role", "button");
      element.setAttribute("aria-label", `${byId[id].title}. ${statusLabel(byId[id].status)}`);
      element.addEventListener("click", e => { e.preventDefault(); e.stopPropagation(); if (!moved) inspect(id); });
      element.addEventListener("keydown", e => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); inspect(id); focus(id); } });
    }
    for (const element of svg.querySelectorAll("g.edge")) {
      const edge = data.edges[Number(element.id.replace("edge-", ""))];
      if (!edge) continue;
      edgeElements.push({element, edge});
      element.setAttribute("tabindex", "0"); element.setAttribute("role", "button");
      element.setAttribute("aria-label", `Show the edge from ${byId[edge.source].title} to ${byId[edge.target].title}`);
      element.addEventListener("click", e => { e.preventDefault(); e.stopPropagation(); if (!moved) inspectEdge(edge); });
      element.addEventListener("keydown", e => { if (e.key === "Enter" || e.key === " ") { e.preventDefault(); inspectEdge(edge); } });
    }
    viewport.addEventListener("wheel", e => { e.preventDefault(); zoom(e.deltaY < 0 ? 1.14 : 1 / 1.14, point(e.clientX, e.clientY)); }, {passive: false});
    viewport.addEventListener("pointerdown", e => {
      if (e.button !== 0) return;
      moved = false; dragging = {x: e.clientX, y: e.clientY, box: [...box], scale: svg.getScreenCTM().a};
      viewport.classList.add("dragging");
    });
    window.addEventListener("pointermove", e => {
      if (!dragging) return;
      const dx = e.clientX - dragging.x, dy = e.clientY - dragging.y;
      if (Math.abs(dx) + Math.abs(dy) > 4) moved = true;
      box = [dragging.box[0] - dx / dragging.scale, dragging.box[1] - dy / dragging.scale, dragging.box[2], dragging.box[3]];
      applyBox();
    });
    const endDrag = () => { dragging = null; viewport.classList.remove("dragging"); };
    window.addEventListener("pointerup", endDrag); window.addEventListener("pointercancel", endDrag);
    $("#zoom-in").addEventListener("click", () => zoom(1.3));
    $("#zoom-out").addEventListener("click", () => zoom(1 / 1.3));
    $("#fit-graph").addEventListener("click", fit);
    $("#focus-node").addEventListener("click", () => focus(selected));
    search.addEventListener("input", highlight);
    search.addEventListener("keydown", e => {
      if (e.key !== "Enter") return;
      const query = search.value.toLowerCase();
      const match = nodes.find(n => `${n.id} ${n.title} ${n.statement}`.toLowerCase().includes(query));
      if (match) { inspect(match.id); focus(match.id); }
    });
    function fromHash() {
      const id = fragment("node-");
      inspect(byId[id] ? id : selected, false);
      if (byId[id]) focus(id);
    }
    window.addEventListener("hashchange", fromHash);
    fromHash();
  }

  function catalog() {
    const list = $("#catalog-list"), query = $("#catalog-search"), scope = $("#catalog-scope");
    const usedIn = {};
    for (const n of nodes) {
      for (const name of n.review_declarations) (usedIn[name] ||= []).push(n);
      for (const name of n.lemmas) (usedIn[name] ||= []).push(n);
    }
    const items = [
      ...Object.values(declarations).map(e => ({...e, group: "review"})),
      ...Object.values(lemmas).filter(e => !declarations[e.name]).map(e => ({...e, group: "lemma"})),
    ].sort((a, b) => (a.module || "").localeCompare(b.module || "") || (a.line || 0) - (b.line || 0) || a.name.localeCompare(b.name));
    function body(e) {
      const parts = [];
      if (e.url) parts.push(`<div class="source-links"><a href="${esc(e.url)}">Lean source ↗</a></div>`);
      parts.push(e.source
        ? `<pre class="statement-pre"><code>${esc(e.source)}</code></pre>`
        : `${e.doc ? `<p class="card-doc">${md(e.doc.trim())}</p>` : ""}<pre class="statement-pre"><code>${esc(e.signature)}</code></pre>`);
      if (e.sha256) parts.push(`<p class="card-file">Fingerprint ${esc(e.sha256)}</p>`);
      if (usedIn[e.name]) parts.push(`<h3>${e.group === "review" ? "Reviewed for" : "Cited by"}</h3><ul class="dependency-list">${usedIn[e.name].map(n => `<li><a href="index.html#node-${encodeURIComponent(n.id)}">${esc(n.title)}</a></li>`).join("")}</ul>`);
      if (e.uses && e.uses.length) parts.push(`<h3>Uses (${e.uses.length})</h3>${declarationList(e.uses)}`);
      if (e.used_by && e.used_by.length) parts.push(`<h3>Used by (${e.used_by.length})</h3>${declarationList(e.used_by)}`);
      if (e.external && e.external.length) parts.push(`<details><summary>Library declarations used (${e.external.length})</summary><ul class="dependency-list">${e.external.map(x => `<li><code>${esc(x.name)}</code><span class="note">${esc(x.origin)}</span></li>`).join("")}</ul></details>`);
      return parts.join("");
    }
    function card(e, open) {
      const label = e.group === "review" ? "To review" : "Cited lemma";
      return `<details class="catalog-card${open ? " highlighted" : ""}" id="decl-${esc(e.name)}" data-name="${esc(e.name)}"${open ? " open" : ""}>
        <summary><div class="catalog-card-title"><strong>${esc(e.display_name)}</strong><span class="expand-marker" aria-hidden="true">+</span></div>
        <div class="badges"><span class="badge">${esc(e.kind)}${e.private ? " (private)" : ""}</span><span class="badge">${label}</span></div>
        ${e.doc ? `<p class="card-doc">${md(e.doc.trim())}</p>` : ""}<p class="card-file">${esc(e.module || "")}${e.line ? ":" + e.line : ""}</p></summary>
        <div class="card-body">${open ? body(e) : ""}</div></details>`;
    }
    let selected = null;
    function render() {
      const q = query.value.trim().toLowerCase();
      const shown = items.filter(e => (scope.value === "all" || e.group === scope.value) &&
        (!q || `${e.name} ${e.doc || ""} ${e.source || ""} ${e.signature || ""}`.toLowerCase().includes(q)));
      list.innerHTML = shown.map(e => card(e, e.name === selected)).join("") || '<p class="empty-state">No declarations match.</p>';
      $("#catalog-count").textContent = `${shown.length} of ${items.length} declarations`;
      for (const details of list.querySelectorAll("details.catalog-card")) details.addEventListener("toggle", () => {
        const body_ = details.querySelector(".card-body");
        if (details.open && !body_.innerHTML) body_.innerHTML = body(items.find(e => e.name === details.dataset.name));
      });
    }
    function fromHash() {
      selected = fragment("decl-");
      if (selected) {
        const e = items.find(i => i.name === selected);
        if (e) scope.value = scope.value === "all" || scope.value === e.group ? scope.value : "all";
      }
      render();
      if (selected) document.getElementById("decl-" + selected)?.scrollIntoView({block: "start"});
    }
    query.addEventListener("input", () => { selected = null; render(); });
    scope.addEventListener("change", () => { selected = null; render(); });
    $("#clear-filters").addEventListener("click", () => { try { history.replaceState(null, "", location.pathname); } catch (error) {} query.value = ""; scope.value = "review"; selected = null; render(); });
    window.addEventListener("hashchange", fromHash);
    fromHash();
  }

  ({graph, catalog}[document.body.dataset.page] || (() => {}))();
})();
