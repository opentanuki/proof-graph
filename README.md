# Open TANUKI Proof Graphs

[Open TANUKI](https://opentanuki.com/) is a catalogue of what is known about
the theoretical complexity and practical efficiency of computing multilinear
and polynomial maps, and many of its results are proved in
[Lean](https://lean-lang.org/), a proof assistant, sometimes together with a
SAT solver. A proof graph makes such a proof reviewable by people: it shows the
formal statements behind a set of results, every definition that their meaning
depends on, and the statements of the lemmas that their proofs pass through,
without the proofs themselves, and draws an arrow from each statement to the
statements whose proofs or hypotheses use it. This repository holds the tool
that builds these graphs from a Lean project and a manifest naming the
statements to show, writing each graph as JSON for the website and as a page
that can be browsed offline.

A graph separates the two kinds of checking that a formal proof needs. Lean,
or a SAT proof checker, checks that each proof establishes its statement, which
the catalogue's verification records replay, while people check that each
statement says what the source claims, which is the review that the graph is
built for. It therefore states what each proof rests on, so that a statement
proved only under an unproved assumption or a SAT certificate says so, and it
gives every statement and definition a fingerprint that changes whenever its
meaning can change, so that each review stays attached to exactly what it
covered.

## Repository layout

The tool is a Python program that drives a Lean program, and the remaining
directories hold its example, guides, and tests:

- `proof_graph.py` builds and checks graphs, and `viewer.py` renders their
  pages from the script, stylesheet, and icon in `assets/`.
- `lean/Export.lean` reads the statements, proofs, and declarations of a
  compiled Lean project, and `lean/versions.json` lists the Lean versions it
  has been tested with.
- `example/` is a small Lean project with two manifests, one for statements
  about quaternions and one for a result certified by a SAT solver, which the
  guides use as their worked examples.
- `docs/` holds the guides, and `tests/` holds the test suite.

## Building a first graph

The tool needs Python 3, [Graphviz](https://graphviz.org/) for drawing the
graph, and Lean with Lake, its build tool, which are best installed through
[elan](https://github.com/leanprover/elan) so that each project gets the Lean
version it names. A graph whose nodes give statements in words also needs
Node.js, with KaTeX installed by `npm install`, to typeset their formulas. From
the repository root, the following commands build the
quaternion example's graph and then rebuild it to check that the result is the
same:

```sh
python3 proof_graph.py example/proof-graph.json
python3 proof_graph.py example/proof-graph.json --check
```

The graph is written to `build/proof-graph/`, where `index.html` shows the
interactive graph, with each statement as it was written in a panel beside it,
and `statements.html` lists every declaration that a reviewer needs to read.
Running the first command with `example/pigeonhole.json --output
build/pigeonhole` builds the SAT example in the same way.

## Writing and checking graphs

New contributors should start with [Writing proof graphs](docs/graphs.md),
which explains how statements and proofs are organized in a Lean project, how
the manifest describes them, how SAT certificates enter a graph, and how the
tool decides what each statement rests on and which declarations need review,
with the examples as running illustrations. [Checking proof
graphs](docs/checking.md) then explains what a build checks and records, how to
replay a graph, which Lean versions are supported, and how to run the tests.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including the guides, the titles and source citations of statements, and the generated graphs, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including the Python and Lean source code, the example project, the stylesheet, the tests, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, the explanatory comments in a Lean file use CC BY 4.0, while its definitions and proofs use MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials, including statements and proofs drawn from other Lean projects, retain their own licenses and attribution requirements.
