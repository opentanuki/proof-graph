# Open TANUKI Proof Graphs

[Open TANUKI](https://opentanuki.com/) is a catalogue of what is known about
the theoretical complexity and practical efficiency of computing multilinear
and polynomial maps, and every result that it presents is backed by a proof
graph in [Lean](https://lean-lang.org/), a proof assistant, whatever the
source of the proof. A proof graph shows the formal statements behind a set of
results as nodes, records which of them are proved and under which axioms, and
draws an arrow from each statement to the statements whose proofs or
hypotheses use it. This repository holds the tool that builds these graphs from
a Lean project and a manifest naming the statements to show, writing each
graph as JSON for the catalogue and the website and as a page that can be
browsed offline.

A graph separates the two kinds of checking that a formal proof needs. Lean
checks that each proof establishes its statement, while people review whether
each statement says what the catalogue claims, so the graph gives every
statement a fingerprint that changes whenever its meaning can change, keeping
each review attached to the exact statement it covered. The graph also states
what each proof rests on, so that a statement proved only under an unproved
assumption is shown as conditional on that assumption rather than as proved.

## Repository layout

The tool is a Python program that drives a Lean program, and the remaining
directories hold its example, guides, and tests:

- `proof_graph.py` builds and checks graphs, and `viewer.py` and `viewer.css`
  render their pages.
- `lean/Export.lean` reads the statements, proofs, and declarations of a
  compiled Lean project, and `lean/versions.json` lists the Lean versions it
  has been tested with.
- `example/` is a small Lean project with a manifest, which the guides use as
  their worked example.
- `docs/` holds the guides, and `tests/` holds the test suite.

## Building a first graph

The tool needs Python 3, [Graphviz](https://graphviz.org/) for drawing the
graph, and Lean with Lake, its build tool, which are best installed through
[elan](https://github.com/leanprover/elan) so that each project gets the Lean
version it names. From the repository root, the following commands build the
graph of the example and then rebuild it to check that the result is the same:

```sh
python3 proof_graph.py example/proof-graph.json
python3 proof_graph.py example/proof-graph.json --check
```

The graph is written to `build/proof-graph/`, where
`dependency_graph.html` shows the drawing and, for each statement, its exact
Lean form, its proof, and the statements it depends on.

## Writing and checking graphs

New contributors should start with [Writing proof graphs](docs/graphs.md),
which explains how statements and proofs are organized in a Lean project, how
the manifest describes them, and how the tool decides what each statement
rests on, with the example as a running illustration. [Checking proof
graphs](docs/checking.md) then explains what a build checks and records, how to
replay a graph, which Lean versions are supported, and how to run the tests.

## Licensing

Open TANUKI uses two licenses.

- **[Creative Commons Attribution 4.0 International (CC BY 4.0)](LICENSE-CONTENT)** covers original prose, artwork, and mathematical content, including the guides, the titles and source citations of statements, and the generated graphs, to the extent protected by copyright or database rights.
- **[MIT](LICENSE)** covers the technical implementation, including the Python and Lean source code, the example project, the stylesheet, the tests, and configuration.

In files that combine both, the prose, artwork, and mathematical content remain under CC BY 4.0 and the code remains under MIT. For example, the explanatory comments in a Lean file use CC BY 4.0, while its definitions and proofs use MIT.

When reusing CC BY 4.0 material, credit Open TANUKI and the identified creators, retain supplied notices, link to the [source](https://opentanuki.com/) and [license](https://creativecommons.org/licenses/by/4.0/), and indicate any changes. Third-party materials, including statements and proofs drawn from other Lean projects, retain their own licenses and attribution requirements.
