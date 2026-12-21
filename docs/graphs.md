# Writing proof graphs

A proof graph records which formal statements stand behind a set of Open
TANUKI results, which of them are proved, and what each proof rests on. Each
statement is a Lean proposition written so that a reviewer can compare it with
the catalogue's claim line by line, while each proof is a Lean theorem that no
one needs to read, since Lean checks it, and so the tool builds the graph from
the compiled project rather than from its source text.

This guide explains how to write a graph, and it is best read through once
before writing a first graph and consulted section by section afterwards. It
begins with how statements and proofs are organized in a Lean project and how
the manifest describes them, then covers how the tool decides what each
statement assumes and how it derives the status and edges of each statement,
and goes on through statement fingerprints and links to the catalogue, ending
with how to read the generated files. The [example project](../example/) is
complete and worth reading alongside the guide, and [Checking proof
graphs](checking.md) explains how to run, record, and replay a build.

## Statements and proofs

A statement is a Lean `abbrev` or `def` whose value is a proposition, that is,
whose type ends in `Prop`, with any parameters and hypotheses it needs written
into its type or value. A proof of a statement, called its witness, is a
theorem whose type is that statement. The example states that zero is a left
zero of the integer Hamilton product in its [specification
module](../example/QuaternionExample/Specs.lean) and proves it in a separate
[proof module](../example/QuaternionExample/Zero.lean):

```lean
/-- Zero times any quaternion `x` is zero. -/
abbrev LeftZero : Prop := ∀ x, mul zero x = zero

theorem left_zero : Statements.LeftZero := by
  intro x
  simp [mul, zero]
```

Statements and the definitions they use belong in specification modules, with
comments that tie each definition and statement to the passage of the source it
formalizes, while witnesses and the lemmas they need belong in proof modules
that introduce no new statements. A reviewer then reads only the specification
modules, since Lean decides whether each witness proves its statement. The
tool accepts a witness when it has a compiled proof and its type is
definitionally equal to the statement applied to all of the statement's
parameters, with the same universe parameters, so a witness can spell the
statement out in full, but it cannot add hypotheses or prove only a special
case.

Lean also reports the axioms that each statement and witness depend on, and the
tool rejects any axiom outside the list `lean.allowed_axioms` in the manifest.
The default list contains `propext`, `Classical.choice`, and `Quot.sound`, the
three axioms on which classical mathematics in Lean rests, while an empty list
requires that no axioms be used. The axiom `sorryAx`, which Lean inserts for
an unfinished proof, is always rejected.

## Statement nodes and the manifest

A statement node is a statement together with its witness, if one exists, a
permanent identifier, a title, and citations of its sources. A node without a
witness is open, recording a statement whose proof is unknown or has not been
formalized. The manifest is a JSON file that lists the Lean modules to read and
the statement nodes to show, as in this excerpt from the [example
manifest](../example/proof-graph.json):

```json
{
  "schema_version": 1,
  "title": "Quaternion multiplication over the integers",
  "lean": {
    "modules": ["QuaternionExample.Specs", "QuaternionExample.Zero", "QuaternionExample.Proofs"]
  },
  "nodes": [
    {
      "id": "associative",
      "title": "Associativity",
      "statement": "QuaternionExample.Statements.Associative"
    },
    {
      "id": "reassociate-four",
      "title": "Reassociation of four factors",
      "statement": "QuaternionExample.Statements.ReassociateFour",
      "witness": "QuaternionExample.Proofs.reassociate_four"
    }
  ]
}
```

The manifest has the following fields:

| Field | Meaning |
|---|---|
| `schema_version` | Version of the manifest format, which is `1`. |
| `title` | Title of the graph. |
| `verification` | Optional identifier of the catalogue verification that the graph supports, as described in [Linking to the catalogue](#linking-to-the-catalogue). |
| `lean.modules` | Lean modules to build and read, including every module that defines a statement or witness and every module whose declarations the proof edges should pass through. |
| `lean.project` | Optional path to the Lake project, which is the directory of the manifest when omitted. |
| `lean.allowed_axioms` | Optional list of the axioms that statements and witnesses may use. |
| `nodes` | Statement nodes, at least one. |

Each statement node has the following fields:

| Field | Meaning |
|---|---|
| `id` | Permanent identifier of the node within the graph, a lowercase slug such as `left-zero`. |
| `title` | Short name of the statement for display. |
| `statement` | Fully qualified Lean name of the statement. |
| `witness` | Fully qualified Lean name of the witness, omitted or `null` for an open node. |
| `hypotheses` | Propositions that the statement assumes as ordinary conditions, as described in [Hypotheses and premises](#hypotheses-and-premises). |
| `sources` | Citations, each with a `label` that names the theorem, equation, or passage, and an optional HTTP or HTTPS `url`. |
| `catalogue` | Catalogue records that the node formalizes, as described in [Linking to the catalogue](#linking-to-the-catalogue). |

Each node names a different statement and a different witness, so that a
statement has one place in the graph. Paths in the manifest are resolved from
the manifest's directory, and a Lake project can serve several manifests, each
written to its own output directory.

## Proofs from other sources

Open TANUKI keeps the graph of every result in its own repositories, so a proof
written in another Lean project enters a graph through a project of Open
TANUKI's own. That project requires the other project as a Lake dependency
pinned to an exact Git revision, states the result in its own specification
module against the catalogue's claim, and proves it with a short witness that
derives the statement from the other project's theorem. The text that
reviewers read is then always written for the catalogue, while the other
project's formulation is checked by Lean wherever the witness uses it, and its
declarations are identified by the pinned revision, as described in [Statement
fingerprints](#statement-fingerprints).

## Hypotheses and premises

What a statement assumes is read from its hypotheses. To find them, the tool
unfolds the statement's definition once, applied to its parameters, and then
unfolds only reducible definitions, which include every `abbrev`. The
hypotheses are the parameters and leading quantified variables whose types are
propositions, so `ReassociateFour` in the example, which begins
`Associative →`, has the hypothesis `Associative`, while a negation such as
`¬ Associative` has none, because Lean's negation is not a reducible
definition.

A hypothesis that mentions the statement of another node makes that node a
premise, which the graph shows as a dashed arrow, so `associative` is a premise
of `reassociate-four`.

Every other proposition in a hypothesis that could be an unproved input must be
declared. A declaration is local when it is defined in the Lean project itself
or in a dependency given by a path, rather than in Lean's own library or in a
Git dependency, and two kinds of declaration count as assumed propositions:

- Any local declaration whose type ends in `Prop`, such as a definition,
  inductive type, structure, or class, which covers both propositions and
  predicates.
- Any other definition whose type is `Prop` after parameters that are all
  implicit or instance arguments, such as a conjecture stated in a library.

Each assumed proposition must be the statement of a node or be listed in the
node's `hypotheses`, which accepts it as an ordinary condition of the
statement. The example's `left-absorbing` node lists `QuaternionExample.IsZero`
in this way, since its statement assumes that `x` is zero in order to conclude
that `xy` is zero. The build fails for an assumed proposition that is neither,
for a listed proposition that the statement does not assume, and for a listed
proposition that is the statement of a node.

These rules make the treatment of every assumption an explicit and reviewable
decision, recorded in the manifest: an input that is not yet proved becomes an
open node, so that every statement resting on it is shown as conditional, and
an ordinary condition of the statement becomes a listed hypothesis. A predicate
from a library with explicit parameters, such as primality of a natural number,
is taken as an ordinary condition without being listed.

## Status

The status of a node follows from its witness and its premises. A node without
a witness is `open`. A node with a witness has open premises, which are its
premises without witnesses together with the open premises of its premises
with witnesses, and it is `proved` when it has no open premises and
`conditional` otherwise, with the open premises listed in `open_premises`.

In the example, `reassociate-four` is conditional on `associative`, and it
would become proved, without any change to its own witness, once `associative`
had a witness. A statement proved under an unproved assumption is therefore
never shown as proved, while one whose assumptions are all proved elsewhere in
the graph is. Nodes with witnesses that are premises of each other, directly or
through other nodes with witnesses, would otherwise appear to support each
other, so the build rejects them.

## Proof edges

A solid arrow, called a proof edge, shows that one witness uses another in its
compiled proof. To find these edges, the tool starts from the declarations that
a witness's proof refers to and follows the values and types of further
declarations, staying within the modules listed in the manifest, until it
reaches the witness of another node. Each edge keeps one shortest chain of
references in `path`, ordered from the dependent witness back to the
prerequisite, and the references along every chain are recorded in
`reference_evidence`.

The edges therefore describe the compiled proof rather than the argument of a
paper. In the example, the witness of `zero-products` applies a private lemma
that uses the witnesses of `left-zero` and `right-zero`, so both edges pass
through that lemma, and a witness that uses a lemma proved independently of
every node has no edge to the nodes it might have used.

## Statement fingerprints

Every node records `statement_sha256`, a SHA-256 hash of its statement and of
everything that the statement's meaning depends on. Local declarations are
hashed by their content as Lean's kernel sees it, which is the type of each
declaration and the value of each definition, while a theorem is hashed by its
statement alone, since any proof of it serves equally. Names of bound
variables, implicit and explicit annotations, comments, and documentation are
left out, and declarations that refer to each other, such as an inductive type
and its constructors, are hashed as one group. A declaration from Lean's own
library is identified by its name and the commit of Lean that built the graph,
and one from a Git dependency by its name and the package's pinned revision.

Two statements with the same fingerprint therefore have the same meaning in
Lean's kernel, so a review recorded against a fingerprint remains valid as long
as the fingerprint is unchanged. Editing a comment leaves every fingerprint
unchanged, while changing a definition, even one that a statement reaches only
through other definitions, changes the fingerprint of every statement that
depends on it. Upgrading Lean or a Git dependency changes the fingerprint of
every statement that uses its declarations, even when those declarations are
unchanged, so an upgrade requires the reviews of the affected statements to be
confirmed again.

## Linking to the catalogue

In the catalogue, a [verification
record](https://github.com/opentanuki/database/blob/main/docs/catalogue.md#verifications)
describes a check that anyone can repeat, together with the results,
algorithms, circuits, or implementations that it checks, and for a check in a
proof assistant it gives each of these targets the declaration that was checked
and its formal statement. A graph supports one verification, which the
manifest names in `verification`, and each node lists the catalogue records it
formalizes in `catalogue`:

```json
"verification": "V000001",
"nodes": [
  {
    "id": "upper-bound",
    "title": "Eight multiplications suffice",
    "statement": "Example.Statements.UpperBound",
    "witness": "Example.Proofs.upper_bound",
    "catalogue": [{"result": "R000001"}]
  }
]
```

Each entry in `catalogue` names one record of type `result`, `algorithm`,
`circuit`, or `implementation` by its catalogue identifier, such as `R000001`.
A node that links a record must have a witness, each record is linked from one
node, and a manifest that links any record must name its verification.

The graph then contains a `catalogue` section that gives the verification and
one target for each linked record, ordered by record type and identifier, so
that the catalogue can compare the graph with its verification record:

| Field | Meaning |
|---|---|
| `result`, `algorithm`, `circuit`, or `implementation` | The linked record. |
| `node` | Identifier of the node that formalizes the record. |
| `declaration` | Fully qualified name of the witness, the declaration that Lean checked. |
| `formal_statement` | The statement as Lean prints it after unfolding, as in the node's `statement_type`. |
| `statement` | Fully qualified name of the statement. |
| `statement_sha256` | Fingerprint of the statement. |
| `status` | Status of the node, `proved` or `conditional`. |
| `open_premises` | Open premises of the node, which belong among the limitations of the verification's scope. |
| `observed_axioms` | Axioms that the statement and witness depend on. |

## Reading a generated graph

A build writes four files: `dependency_graph.json`, the complete graph that the
catalogue and the website read, `dependency_graph.dot` and
`dependency_graph.svg`, the drawing in the format of Graphviz and as an image,
and `dependency_graph.html`, a page that shows the drawing and every node and
needs no network access.

In the drawing, arrows point from a prerequisite to the node that depends on
it, with solid proof edges and dashed premise edges. Proved nodes are green,
conditional nodes are amber, and open nodes are gray with a dashed outline, and
every node that is not proved also shows its status in its label. Selecting a
node moves to its entry below the drawing, which shows the statement's Lean
name, module, printed form, and fingerprint, followed by its open premises,
listed hypotheses, witness, axioms, catalogue records, sources, and
dependencies, where the chain of references behind each proof edge can be
expanded.

In the JSON file, each node repeats the fields of the manifest and adds what the
build found:

| Field | Meaning |
|---|---|
| `statement_module`, `witness_module` | Modules that define the statement and the witness. |
| `statement_type` | The statement as Lean prints it after the unfolding described in [Hypotheses and premises](#hypotheses-and-premises). |
| `witness_type` | Type of the compiled witness as Lean prints it. |
| `statement_sha256` | Fingerprint of the statement. |
| `axioms` | Axioms that the statement and witness depend on. |
| `premises` | Nodes whose statements the hypotheses mention. |
| `status` | `proved`, `conditional`, or `open`. |
| `open_premises` | Open premises of a node with a witness. |

Each edge gives its `source`, `target`, and `kind`, which is `proof` or
`premise`, and a proof edge also gives its `path`. The `build` section records
how the graph was built, as described in [Checking proof
graphs](checking.md#the-build-record).
