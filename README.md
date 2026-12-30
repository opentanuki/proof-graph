# Open TANUKI Proof Graph Tool

This repository holds the proof graph tool of Open TANUKI, an open database for
algebraic complexity theory and arithmetic algorithms. Many results of Open
TANUKI are proved in [Lean](https://lean-lang.org/), sometimes together with a
SAT solver, and a proof graph makes such a proof reviewable by people. It shows
the formal statements behind a set of results, every definition that their
meaning depends on, and the lemmas that their proofs pass through, with an arrow
from each statement to the statements whose proofs or hypotheses use it.

For the full picture of Open TANUKI, see the [main
repository](https://github.com/opentanuki/opentanuki), the
[database](https://github.com/opentanuki/database), and the
[API](https://github.com/opentanuki/api). The published graphs are in
[proof-graphs](https://github.com/opentanuki/proof-graphs).

## Overview

A graph separates the two kinds of checking that a formal proof needs. Lean, or
a SAT proof checker, checks that each proof establishes its statement, while
people check that each statement says what the source claims, and the graph is
built for that review. It marks every statement that rests on an unproved
assumption or a SAT certificate, and it gives every statement and definition a
fingerprint that changes whenever its meaning can change, so each review stays
attached to exactly what it covered.

The tool needs Python 3, [Graphviz](https://graphviz.org/), and Lean with Lake,
which [elan](https://github.com/leanprover/elan) installs in the version that
each project names. A graph whose statements are also written in words needs
Node.js, with KaTeX installed by `npm install`. From the repository root, these
commands build the graph of the example and rebuild it to check that the result
is the same:

```sh
python3 proof_graph.py example/proof-graph.json
python3 proof_graph.py example/proof-graph.json --check
```

The graph is written to `build/proof-graph/`, where `index.html` shows it.
[Writing proof graphs](docs/graphs.md) explains how a manifest describes a graph
and how the tool decides what each statement rests on, and [Checking proof
graphs](docs/checking.md) explains what a build checks and records.

## Repository layout

- `proof_graph.py` builds and checks graphs, and `viewer.py` renders their pages
  from the script, the stylesheet, and the icon in `assets/`.
- `lean/Export.lean` reads the statements, proofs, and declarations of a
  compiled Lean project, and `lean/versions.json` lists the Lean versions it has
  been tested with.
- `example/` is a small Lean project with two manifests, one for statements
  about quaternions and one for a result certified by a SAT solver, which the
  guides use as their worked examples.
- `docs/` holds the guides, and `tests/` holds the test suite.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including the guides, the titles and source citations of statements, and the generated graphs, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including the Python and Lean source code, the example project, the stylesheet, the tests, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, the explanatory comments in a Lean file use CC BY 4.0, while its definitions and proofs use MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials, including statements and proofs drawn from other Lean projects, retain their own licenses and attribution requirements.
