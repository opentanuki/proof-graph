# Writing proof graphs

A proof graph makes a formal proof reviewable by people. Lean checks that a
proof establishes its statement, but only a person can check that the statement,
together with every definition it uses, says what the source claims, and in a
large proof these definitions are scattered across many files among thousands of
lines of proof. A graph collects them: it shows the statements behind a set of
Open TANUKI results, every definition that their meaning depends on, and the
statements of the lemmas that their proofs pass through, while leaving out the
proofs themselves, which Lean or a SAT proof checker has already checked. The
graph is a guide to the evidence rather than evidence itself, since the
replayable checks behind each result are recorded in the verification records of
the Open TANUKI database, which link to the graph.

This guide explains how to write a graph, and it is best read through once
before writing a first graph and consulted section by section afterwards. It
begins with how statements and proofs are organized in a Lean project and how
the manifest describes them, then covers results that rest on SAT certificates,
how the tool decides what each statement assumes, and how it derives the status
and edges of each statement, and goes on through the declarations that the graph
presents for review, their fingerprints, and links to the records of Open
TANUKI, ending with how to read the generated files. The [example
project](../example/) contains two complete graphs that are worth reading
alongside the guide, and [Checking proof graphs](checking.md) explains how to
run, record, and replay a build.

## Statements and proofs

A statement is a Lean `abbrev` or `def` whose value is a proposition, that is,
whose type ends in `Prop`, with any parameters and hypotheses it needs written
into its type or value. A proof of a statement, called its witness, is a theorem
whose type is that statement. The quaternion example states that zero is a left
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
that introduce no new statements. A reviewer then reads only what the
specification modules define, since Lean decides whether each witness proves its
statement. The tool accepts a witness when it has a compiled proof and its type
is definitionally equal to the statement applied to all of the statement's
parameters, with the same universe parameters, so a witness can spell the
statement out in full, but it cannot add hypotheses or prove only a special
case.

A theorem can also serve as its own statement, which suits a project whose
results are stated directly as theorems rather than through separate
propositions. The statement is then the theorem's type, shown as written in the
source up to the start of its proof, and the theorem is its own witness, as for
`zero_commutes` in the quaternion example's
[proofs](../example/QuaternionExample/Proofs.lean):

```lean
/-- Multiplying by zero on the left gives the same result as on the right. -/
public theorem zero_commutes (x : Quaternion) : mul zero x = mul x zero :=
  (left_zero x).trans (right_zero x).symm
```

Lean also reports the axioms that each statement and witness depend on, and the
tool rejects any axiom outside the list `lean.allowed_axioms` in the manifest.
The default list contains `propext`, `Classical.choice`, and `Quot.sound`, the
three axioms on which classical mathematics in Lean rests, while an empty list
requires that no axioms be used. The axiom `sorryAx`, which Lean inserts for an
unfinished proof, is always rejected.

## Statement nodes and the manifest

A statement node is a statement together with its witness or certificate, if one
exists, a permanent identifier, a title, and citations of its sources. A node
with neither is open, recording a statement whose proof is unknown or has not
been formalized. The manifest is a JSON file that lists the Lean modules to read
and the statement nodes to show, as in this excerpt from the [quaternion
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
| `lean.modules` | Lean modules to build and read, including every module that defines a statement or witness. |
| `lean.project` | Optional path to the Lake project, which is the directory of the manifest when omitted. |
| `lean.allowed_axioms` | Optional list of the axioms that statements and witnesses may use. |
| `lean.review_packages` | Optional list of Git dependencies whose declarations are reviewed with the project's own, as described in [Proofs from other sources](#proofs-from-other-sources). |
| `lean.repository` | Optional `url` and `rev` of the Git repository that holds the project, from which the graph links each declaration to its source. |
| `nodes` | Statement nodes, at least one. |

Each statement node has the following fields:

| Field | Meaning |
|---|---|
| `id` | Permanent identifier of the node within the graph, a lowercase slug such as `left-zero`. |
| `title` | Short name of the statement for display. |
| `informal` | The statement in words, one sentence or two of the form "Let ... Then ...", with formulas in `$...$`. The viewer typesets the formulas with KaTeX and shows the sentence above the Lean statement, so that a reader can follow the graph without reading Lean; it must say what the Lean statement says, with every hypothesis. |
| `statement` | Fully qualified Lean name of the statement. |
| `witness` | Fully qualified Lean name of the witness, omitted for a theorem statement, which is its own witness, and omitted or `null` for a node without one. |
| `certificate` | SAT certificate behind the statement, as described in [Results certified by SAT solvers](#results-certified-by-sat-solvers), given in place of a witness. |
| `hypotheses` | Propositions that the statement assumes as ordinary conditions, as described in [Hypotheses and premises](#hypotheses-and-premises). |
| `sources` | Citations, each with a `label` that names the theorem, equation, or passage, and an optional HTTP or HTTPS `url`. |
| `catalogue` | Identifiers of the Open TANUKI records that the node formalizes, as described in [Linking to Open TANUKI](#linking-to-open-tanuki). |

Each node names a different statement and a different witness, so that a
statement has one place in the graph. Paths in the manifest are resolved from
the manifest's directory, and a Lake project can serve several manifests, each
written to its own output directory, as the example project does for its
quaternion and pigeonhole graphs.

## Proofs from other sources

Open TANUKI keeps the graph of every result in its own repositories, so a proof
written in another Lean project enters a graph through a project of Open
TANUKI's own, which requires the other project as a Lake dependency pinned to an
exact Git revision. The graph's nodes can then name the other project's theorems
as their statements, or the Open TANUKI project can state a result in its own
words and prove it from the other project's theorem.

A Git dependency is normally treated as a library, like Mathlib, whose
declarations are listed by name and identified by the pinned revision, but the
definitions of a proof under review must be read in full. Listing the dependency
in `lean.review_packages` makes the build treat its declarations as the
project's own: they are shown as written and marked for review, they are
fingerprinted by their content, their source files are hashed into the build
record, and their propositions are subject to the rules of [Hypotheses and
premises](#hypotheses-and-premises). The graph links each of these declarations
to its source at the pinned revision when the dependency is hosted on GitHub.

## Results certified by SAT solvers

Some results rest on a search too large for a proof assistant, in which a SAT
solver shows that a Boolean formula in conjunctive normal form (CNF) has no
satisfying assignment and writes a proof of this in a format such as DRAT or
LRAT, which a separate proof checker then verifies. Such a result enters a graph
as a certified node, whose statement asserts in Lean that a formula defined in
Lean is unsatisfiable, and as a bridge theorem with a witness, whose statement
assumes the certified statement and derives the mathematical claim from it. The
[pigeonhole example](../example/PigeonholeExample/Specs.lean) encodes seating
three pigeons in two holes, with one hole per pigeon and no shared holes, as the
formula `pigeonhole`, and derives that no map from three elements to two is
injective:

```lean
abbrev PigeonholeUnsat : Prop := pigeonhole.Unsat

abbrev NoInjection : Prop :=
  PigeonholeUnsat → ∀ f : Fin 3 → Fin 2, ∃ i j, i ≠ j ∧ f i = f j
```

The certified node gives a `certificate` in place of a witness:

```json
{
  "id": "pigeonhole-unsat",
  "title": "The pigeonhole formula is unsatisfiable",
  "statement": "PigeonholeExample.Statements.PigeonholeUnsat",
  "certificate": {
    "formula": "PigeonholeExample.pigeonhole",
    "dimacs": "sat/pigeonhole.cnf",
    "format": "lrat",
    "proof": "sat/pigeonhole.lrat"
  }
}
```

| Field | Meaning |
|---|---|
| `formula` | Fully qualified Lean name of the formula, a value of type `Std.Sat.CNF Nat`. |
| `dimacs` | Path of the formula in DIMACS format, the input that the solver and the proof checker read. |
| `format` | Format of the proof, such as `lrat` or `drat`. |
| `proof` | Optional path of the proof file, whose hash the graph records. |

The statement of a certified node must be `Std.Sat.CNF.Unsat` applied to the
formula, and the build evaluates the formula in Lean, writes it in DIMACS
format, and requires the DIMACS file to contain the same clauses in the same
order, ignoring comments and line breaks, under a problem line that counts them
correctly. The formula that a reviewer reads in Lean is therefore the formula
that the proof checker read, and a review of the encoding reduces to reading its
Lean definitions, which the graph presents with the statement. The graph records
the hashes of the DIMACS and proof files but does not check the proof, which is
the work of the verification record whose runs replay the proof checker.

## Hypotheses and premises

What a statement assumes is read from its hypotheses. To find them, the tool
unfolds the statement's definition once, applied to its parameters, and then
unfolds only reducible definitions, which include every `abbrev`. The hypotheses
are the parameters and leading quantified variables whose types are
propositions, so `ReassociateFour` in the quaternion example, which begins
`Associative →`, has the hypothesis `Associative`, while a negation such as `¬
Associative` has none, because Lean's negation is not a reducible definition.

A hypothesis that mentions the statement of another node makes that node a
premise, which the graph shows as a dashed arrow, so `associative` is a premise
of `reassociate-four`, and `pigeonhole-unsat` is a premise of `no-injection`.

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
node's `hypotheses`, which accepts it as an ordinary condition of the statement.
The quaternion example's `left-absorbing` node lists `QuaternionExample.IsZero`
in this way, since its statement assumes that `x` is zero in order to conclude
that `xy` is zero. The build fails for an assumed proposition that is neither,
for a listed proposition that the statement does not assume, and for a listed
proposition that is the statement of a node.

These rules make the treatment of every assumption an explicit and reviewable
decision, recorded in the manifest: an input that is not yet proved becomes an
open node, so that every statement resting on it is shown as conditional, and an
ordinary condition of the statement becomes a listed hypothesis. A predicate
from a library with explicit parameters, such as primality of a natural number,
is taken as an ordinary condition without being listed.

## Status

The status of a node follows from its witness or certificate and from its
premises. A node with a certificate is `certified`, and a node with neither a
witness nor a certificate is `open`. A node with a witness rests on its
premises: on each premise without a witness, and, through each premise with a
witness, on whatever that premise rests on. Of the nodes it rests on, the open
ones are listed in `open_premises` and the certified ones in `certificates`, and
the node is `conditional` when it rests on an open node, `certified` when it
rests only on certified nodes, and `proved` when it rests on neither.

In the quaternion example, `reassociate-four` is conditional on `associative`,
and it would become proved, without any change to its own witness, once
`associative` had a witness, while in the pigeonhole example, `no-injection` is
certified because it rests on the certificate of `pigeonhole-unsat`. A statement
proved under an unproved assumption is therefore never shown as proved, and one
that rests on a SAT certificate always says so. Nodes with witnesses that are
premises of each other, directly or through other nodes with witnesses, would
otherwise appear to support each other, so the build rejects them.

## Proof edges and lemmas

A solid arrow, called a proof edge, shows that one witness uses another in its
compiled proof. To find these edges, the tool starts from the declarations that
a witness's proof refers to and follows the values and types of further
declarations, staying within the project's own declarations, until it reaches
the witness of another node. Each edge keeps one shortest chain of references in
`path`, ordered from the dependent witness back to the prerequisite, and the
references along every chain are recorded in `reference_evidence`.

The lemmas of a node are the theorems written in the project's source that its
witness's proof cites directly, looking through the auxiliary declarations that
Lean generates for the proof itself, and they include the witnesses of other
nodes that the proof cites. Their statements, shown as written up to the start
of their proofs, outline the proof one level down, so that a reader can see how
it is assembled without reading it, while the lemmas that these lemmas use are
left out. Lean has checked every lemma, so none of them needs review. In the
quaternion example, the witness of `zero-products` cites a private lemma that
uses the witnesses of `left-zero` and `right-zero`, so that lemma is the node's
one lemma and both proof edges pass through it.

## Definitions

A manifest may list, under `definitions`, the definitions that its statements
are about: the objects, the measures, and the constructions that a reader must
understand to read the statements. Each entry has an `id`, a `title`, the
`declaration` that it names, which must be among the declarations that the
statements use, and an `informal` sentence that defines it exactly. The viewer
draws the definitions as square boxes and prints "Definition" and the title in
front of the sentence, where a statement node has "Theorem" and its title.

A dotted arrow leads from a definition to each statement that uses it, whether
directly or through named propositions and definitions that the manifest does
not list, and from a listed definition to each listed definition that uses it. A
dotted arrow means that a statement is about the definition, not that its proof
uses it, so it does not change the status of any node. The definitions that use
no other listed definition form the bottom row of a small graph, and in a large
graph each sits near the statements that use it.

To keep the drawing readable, an arrow that a longer path of drawn arrows
already implies is left out of the picture, though the graph data and every
statement's panel keep it. A graph is drawn from its prerequisites at the bottom
to its results at the top. When many results sit on one level, they are spread
over three rows, and in a large graph every crowded level is spread over four.

## Declarations

The declarations of a graph are the definitions, structures, and theorems that
its statements mention, followed through every declaration they mention in turn,
as far as the declarations of the project itself reach, so together they are
everything that must be compared with the sources. For the quaternion example's
`left-absorbing` node, they are the statement itself, `IsZero`, `Quaternion`,
`mul`, and `zero`, and for the pigeonhole example's `no-injection` node, they
are the two statements and the encoding, while the `assignment` of pigeons to
holes that the proof constructs is left out, since no statement mentions it.

Each declaration is shown as it was written in the source, including its
documentation, with a theorem cut before its proof, and is linked to its source
file when the graph knows the repository. Declarations that Lean generates, such
as the fields and constructors of a structure or the equations of a definition
by pattern matching, are folded into the declaration that produced them, and
declarations from Lean's own library or a Git dependency that is not under
review are listed by name, with a link to their documentation for Lean,
Batteries, and Mathlib.

## Statement fingerprints

Every node records `statement_sha256`, a SHA-256 hash of its statement and of
everything that the statement's meaning depends on, and every declaration
records the same kind of hash in `sha256`. Local declarations are hashed by
their content as Lean's kernel sees it, which is the type of each declaration
and the value of each definition, while a theorem is hashed by its statement
alone, since any proof of it serves equally. Names of bound variables, implicit
and explicit annotations, comments, and documentation are left out, and
declarations that refer to each other, such as an inductive type and its
constructors, are hashed as one group. A declaration from Lean's own library is
identified by its name and the commit of Lean that built the graph, and one from
a Git dependency by its name and the package's pinned revision.

Two statements with the same fingerprint therefore have the same meaning in
Lean's kernel, so a review recorded against a fingerprint remains valid as long
as the fingerprint is unchanged, and a review of a single declaration can be
recorded against that declaration's hash and reused by every statement that
depends on it. Editing a comment leaves every fingerprint unchanged, while
changing a definition, even one that a statement reaches only through other
definitions, changes the fingerprint of every statement that depends on it.
Upgrading Lean or a Git dependency changes the fingerprint of every statement
that uses its declarations, even when those declarations are unchanged, so an
upgrade requires the reviews of the affected statements to be confirmed again.

## Linking to Open TANUKI

Each node lists in `catalogue` the identifiers of the Open TANUKI records that
it formalizes, such as the result `R000001` or the map `M000001`, so that the
graph can link to the pages that present them. The link in the other direction
belongs to the database: a [verification
record](https://github.com/opentanuki/database/blob/main/docs/catalogue.md#verifications)
of a proof in Lean gives, in its `formalization.correspondence` field, the
location of an explanation of how the formal statement matches the claim of the
record, which is the address of the graph's page. The verification record, not
the graph, holds the commands that replay the proof and the outcomes of its
runs.

## Reading a generated graph

A build writes `dependency_graph.json`, the complete graph that the website
reads, `dependency_graph.dot` and `dependency_graph.svg`, the drawing in the
format of Graphviz and as an image, and two pages with their assets, which need
no network access: `index.html`, the interactive graph, and `statements.html`,
the statement catalog.

The graph page draws each statement as a box, with every prerequisite below the
statements that depend on it, solid proof edges, and dashed premise edges.
Proved nodes have a lavender outline, certified nodes a light blue one,
conditional nodes an amber dashed one, and open nodes a gray dashed one, and
every node that is not proved also shows its status in its label. The drawing
can be dragged, zoomed, and searched, and it opens with the first node of the
manifest selected. Selecting a node outlines the statements it uses in green and
those that use it in blue, and shows in the panel beside the drawing its status,
its records in Open TANUKI and its sources, the statement as written and as Lean
elaborates it, the nodes it rests on, its listed hypotheses, its certificate,
the statements it uses and that use it, the declarations to review, and the
lemmas that its proof cites, followed by its axioms and fingerprint. Selecting
an edge shows the chain of compiled references behind it.

The catalog lists the declarations to review and the cited lemmas, each with its
source as written, a link to that source, its fingerprint, the statements that
it serves, and the declarations it uses and is used by, and it can be searched
and narrowed to either list. Every declaration named on the graph page links to
its entry in the catalog.

In the JSON file, each node repeats the fields of the manifest and adds what the
build found:

| Field | Meaning |
|---|---|
| `statement_module`, `witness_module` | Modules that define the statement and the witness. |
| `statement_type` | The statement as Lean prints it after the unfolding described in [Hypotheses and premises](#hypotheses-and-premises). |
| `witness_type` | Type of the compiled witness as Lean prints it. |
| `statement_sha256` | Fingerprint of the statement. |
| `statement_declaration` | The declaration that defines the statement. |
| `review_declarations` | Declarations that the statement depends on, which a review of the node covers. |
| `lemmas` | Lemmas that the witness's proof cites directly. |
| `certificate` | Formula and format of a certificate, with the path, hash, and size of the DIMACS file and the path and hash of the proof file. |
| `axioms` | Axioms that the statement and witness depend on. |
| `premises` | Nodes whose statements the hypotheses mention. |
| `status` | `proved`, `certified`, `conditional`, or `open`. |
| `open_premises`, `certificates` | Open and certified nodes that a node with a witness rests on. |

The `declarations` object gives each declaration under its Lean name, with its
`display_name`, `kind`, `module`, `line`, source `url`, `doc`, `signature`,
`source`, and `sha256`, the declarations it `uses` and is `used_by`, and the
`external` declarations it uses from Lean's library and Git dependencies that
are not under review. The `lemmas` object gives each cited lemma in the same
way, without the hash and references. Each edge gives its `source`, `target`,
and `kind`, which is `proof` or `premise`, and a proof edge also gives its
`path`. The `build` section records how the graph was built, as described in
[Checking proof graphs](checking.md#the-build-record).
