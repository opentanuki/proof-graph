# Checking proof graphs

A build compiles a Lean project, checks every statement node against what Lean
compiled, and records exactly what the graph was built from, so that anyone with
the same inputs can replay the build and obtain the same graph. This guide
explains how to run a build, what it checks, what its record contains, how to
replay a graph, which Lean versions are supported, how to run the tests, and
what the checks leave to reviewers. It assumes familiarity with [Writing proof
graphs](graphs.md), which defines the statements, witnesses, and nodes being
checked.

## Running a build

The tool needs Python 3, [Graphviz](https://graphviz.org/), and Lean with Lake,
installed through [elan](https://github.com/leanprover/elan) so that each
project gets the Lean version that its `lean-toolchain` file names. A build
takes the path of a manifest, as in the following command from the repository
root:

```sh
python3 proof_graph.py example/proof-graph.json
```

The tool first builds the listed modules with Lake and then runs the Lean
program in [lean/Export.lean](../lean/Export.lean) inside the project, which
reads the compiled statements, witnesses, and declarations and passes them back
for checking. The graph is written to `build/proof-graph/` unless `--output`
names another directory, and `--lake` gives the path of a Lake executable that
is not on the search path. On a shared machine, `--jobs` bounds the number of
Lean processes and threads that run at once, and `--memory` limits the address
space of each Lake and Lean process to the given number of GiB. A build that
fails a check prints one line starting with `proof-graph:` that names the
problem, exits with a nonzero status, and leaves any earlier graph in the output
directory unchanged.

A large project can take hours to compile, so `--prebuilt` names a directory of
modules that an earlier build of the same sources compiled, such as the output
of a project's own replay script. The tool then skips the build and reads these
modules ahead of any that Lake has compiled, taking the rest of its environment,
including the compiled dependencies, from Lake, and the build record marks the
graph as built from prebuilt modules. Lean checks the proofs when it compiles
the modules, so a graph built from prebuilt modules shows what that earlier
build checked, and the source hashes in the build record identify the sources
that the modules must have been compiled from.

## What a build checks

Beyond the form of the manifest, a build checks that the project and the
manifest agree with each other:

- **Lean version.** The project's `lean-toolchain` names a tested Lean release,
  and Lake runs that release.
- **Locations.** Every statement and witness is defined in a module listed in
  `lean.modules`, and every local module that these modules import has a source
  file.
- **Statements and witnesses.** Every statement is a definition whose type ends
  in `Prop`, and every witness has a compiled proof whose type is definitionally
  equal to its statement applied to all of the statement's parameters, with the
  same universe parameters.
- **Axioms.** Every statement and witness depends only on the axioms in
  `lean.allowed_axioms`, and never on `sorryAx`.
- **Hypotheses.** Every assumed proposition in the hypotheses of a statement is
  the statement of a node or is listed in the node's `hypotheses`, and every
  listed hypothesis is assumed.
- **Premises.** No nodes with witnesses are premises of each other, directly or
  through other nodes with witnesses.
- **Certificates.** The statement of every certified node is the
  unsatisfiability of its formula, a value of type `Std.Sat.CNF Nat`, and the
  DIMACS file contains exactly the clauses of that formula in the same order.
- **Links to Open TANUKI.** Every linked record has the form of an identifier of
  Open TANUKI.
- **Repository.** When the manifest gives `lean.repository`, the project's own
  source files are tracked by Git and identical to their content at the stated
  revision, so that every source link shows the code that was read.
- **Review packages.** Every package in `lean.review_packages` is a Git
  dependency in `lake-manifest.json`.

## The build record

The `build` section of the graph records everything that the graph depends on,
so that a reader can tell whether two graphs were built from the same inputs:

| Field | Meaning |
|---|---|
| `lean_version`, `lean_githash` | Release and commit of the Lean that compiled the project. |
| `toolchain` | Contents of the project's `lean-toolchain` file. |
| `exporter_sha256` | SHA-256 hash of the Lean program that read the project. |
| `manifest_sha256` | SHA-256 hash of the manifest. |
| `lakefiles` | SHA-256 hash of the project's Lake configuration, keyed by file name. |
| `lake_manifest_sha256` | SHA-256 hash of `lake-manifest.json`, which pins the dependencies, or `null` when the project has no such file. |
| `packages` | Each dependency in `lake-manifest.json`, with the URL and revision of a Git dependency, marked with `review` when it is under review, and the directory of a path dependency. |
| `sources` | SHA-256 hash of the source file of every local module that the listed modules import, keyed by module name. |
| `modules` | The modules listed in the manifest. |
| `allowed_axioms` | The axioms that statements and witnesses may use. |
| `prebuilt` | Whether the graph was built from prebuilt modules. |
| `repository` | The repository of the project, when the manifest gives one. |

The record identifies the project's own code by the hashes of its source files
rather than by a Git commit, because a graph is often stored in the repository
whose code it describes, where recording the commit would change the commit. The
hashes cover every local file that the graph can depend on, including those
whose changes leave every statement's fingerprint unchanged, such as a proof
that was rewritten.

## Replaying a graph

The option `--check` replays a build and compares the files it would write with
those already in the output directory, byte for byte, without changing them:

```sh
python3 proof_graph.py example/proof-graph.json --check
```

A replay that finds a missing or different file fails and names it. The JSON
file depends only on the manifest and the certificate files it names, the
project and its dependencies, the Lean version that `lean-toolchain` fixes, and
this tool, while the drawing and the pages also depend on the version of
Graphviz, so a replay of every file needs the Graphviz version that produced
them.

## Lean versions

The Lean program that reads a project uses Lean's interface for inspecting
compiled declarations, which can change from one Lean release to the next, so
each release is supported only after it has been tested. The file
[lean/versions.json](../lean/versions.json) maps every tested release to the
program used with it, and a build stops before compiling anything when the
project's `lean-toolchain` names a release that the file does not list:

```json
{
  "4.34.1": "Export.lean",
  "4.35.0": "Export.lean",
  "4.36.0": "Export.lean"
}
```

To support another release, install it with elan, add it to the file, and run
the test suite, which builds the example with every listed release that is
installed. A release for which the program no longer compiles receives its own
copy of the program, adapted to that release and named in the file, so that the
releases tested earlier keep the program they were tested with.

## Running the tests

The test suite runs from the repository root with the following command:

```sh
python3 -m unittest discover -s tests -v
```

The first tests check the manifest rules, the derivation of status from premises
and certificates, the reading of DIMACS files, and the fingerprint scheme
without running Lean. The remaining tests build copies of the example project
and check that changing a definition changes the fingerprints of the statements
that depend on it while editing a comment does not, that a negated statement has
no premise, that an unlisted assumed proposition is rejected, that declarations
are shown as written and lemmas cut before their proofs, that a theorem serves
as its own statement, that prebuilt modules give the same graph, that source
links require the stated revision, that a review package's definitions are shown
for review, that a DIMACS file differing from its formula is rejected, and that
the quaternion graph builds with every listed Lean release that is installed.
The pigeonhole graph is built only with the example project's own release, since
its encoding uses a form of `Std.Sat.CNF` that earlier releases lack. These
tests are skipped when Lake or Graphviz is not available.

## What remains for review

A successful build establishes that each witness proves its statement in Lean,
using only the allowed axioms, that every assumption of every statement is
either a node or a listed hypothesis, and that each certified formula is the one
in its DIMACS file, which leaves the review of meaning to people. Reviewers read
the declarations marked for review and decide whether each statement, together
with the definitions it uses, says what the record in Open TANUKI claims,
whether each listed hypothesis is a condition that the record's claim also
states, and whether each SAT encoding expresses the condition it is meant to.
The proofs of SAT certificates are checked by the runs of the verification
record rather than by the build, and a review applies to the statement or
declaration whose fingerprint it records, so a later build that changes the
fingerprint requires the review to be repeated.
