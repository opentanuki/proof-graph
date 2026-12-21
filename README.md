# Open TANUKI proof graphs

Build a proof graph from a manifest and a Lean project. A claim has a stable ID,
a Lean specification, and an optional proof witness. The generator checks each
witness against its specification, audits the axioms, and draws edges from
compiled Lean references. Each graph exports a browsable page and JSON, DOT, and
SVG files.

## Run the example

Install Python 3, Graphviz (`dot`), and Lean with Lake. The example pins Lean
4.35.0 and uses only Lean's bundled libraries.

```sh
python3 proof_graph.py example/proof-graph.json
python3 proof_graph.py example/proof-graph.json --check
```

Open [the generated graph](build/proof-graph/dependency_graph.html). Click a
node to view its specification, witness, and incoming dependency paths. The
example formalizes zero multiplication for the integer Hamilton product, an
instance of Open TANUKI map `M000001`. It also includes an open associativity
claim and a proof of four-factor reassociation given associativity.

Pass `--lake /path/to/bin/lake` to use a specific Lake executable. Pass
`--output build/my-graph` to select another output directory. `--check` replays
compilation, the audits, and graph generation, then compares all four artifacts
byte for byte. Use the same Lean and Graphviz versions for a byte-for-byte replay.

## Use the template with another project

1. Keep definitions and source-commented propositions in specification modules.
   Define each claim with a Lean `abbrev` or `def` returning `Prop`, with any
   required parameters and hypotheses. Put proof witnesses in proof modules.
   See the example [specifications](example/QuaternionExample/Specs.lean) and
   [proofs](example/QuaternionExample/Proofs.lean).
2. Copy the [example manifest](example/proof-graph.json) and list the modules
   that define the statements, witnesses, and helpers whose references the
   graph should follow. Set `lean.project` to the Lake project directory when
   it differs from the directory containing the manifest. Relative paths are
   resolved from the manifest.
3. Run `python3 /path/to/proof-graph/proof_graph.py path/to/manifest.json`.
   A Lake project can serve multiple manifests. Give each graph its own output
   directory.

| Manifest field | Meaning |
| --- | --- |
| `schema_version` | Use `1` for this format. |
| `title` | Graph title. |
| `lean.modules` | Lean module names to build and inspect, including helper modules whose bodies should be traversed. |
| `lean.project` | Optional Lake project path. Defaults to the manifest's directory. |
| `lean.allowed_axioms` | Optional list. Defaults to `Classical.choice`, `Quot.sound`, and `propext`. An empty list requires zero axioms. The audit always rejects `sorryAx`. |
| `claims[].id` | Stable lowercase slug, used for links and JSON edge endpoints. |
| `claims[].title` | Human-readable claim name. |
| `claims[].statement` | Fully qualified Lean name of the specification. A statement belongs to one node per graph. |
| `claims[].witness` | Fully qualified Lean proof name. Omit it or use `null` for an open claim. Add multiple citations to a node when they share a witness. |
| `claims[].sources` | Optional citations with a `label` and optional HTTP(S) `url`. Include the source's theorem, equation, or passage in the label. |
| `claims[].catalogue_ids` | Optional Open TANUKI record IDs for linking graph claims to the catalogue. |

## Read the generated graph

Arrows point from prerequisite to dependent. Solid `proof` edges start at a
constant referenced in a compiled witness body and can follow type or value
references through intermediate declarations. The search stays in the listed
modules and stops when it reaches another displayed witness. Each edge retains
one shortest reference chain, ordered from the dependent witness back to the
prerequisite witness. JSON `reference_evidence` records the references for every
hop. These are dependencies of the particular compiled proof.

Dashed `premise` edges point from a named claim to a specification that mentions
it in a propositional hypothesis. Read the Lean statement for the exact
hypothesis. An audited claim with a named premise is `conditional`. An audited
claim with a witness and no named premise is `proved`. Claims without a witness
are `open`.

The JSON includes Lean declaration names, their defining modules, printed
statement and witness types, the axioms observed across the statement and
witness, the Lean version, and the manifest hash. The witness audit requires a
compiled proof body and a type definitionally equal to the full specification,
with the same universe parameter count. Source correspondence is recorded by
the graph author in Lean comments and citations.
