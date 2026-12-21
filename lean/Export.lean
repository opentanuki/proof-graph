-- A plain Lean file loads the private bodies needed for reference inspection.
-- PROJECT_IMPORTS
import Lean

open Lean Meta Elab Command

set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option pp.proofs true
set_option pp.universes true

private structure Node where
  id : String
  statement : Name
  witness : Option Name
  deriving FromJson

private structure Pin where
  origin : String
  directory : String
  deriving FromJson

private structure ExportInput where
  modules : Array Name
  nodes : Array Node
  pinned : Array Pin
  deriving FromJson

/-! ## Origins

Every imported module either comes from a pinned origin, which is the Lean
toolchain or a Git package of the Lake project, or it is local. Local
declarations are fingerprinted by content, and pinned ones by name. -/

-- Origin of each imported module, indexed like `allImportedModuleNames`
private def moduleOrigins (pins : Array Pin) : MetaM (Array (Option String)) := do
  let sysroot := ((← IO.FS.realPath (← IO.appDir)).parent.getD ".").toString
  let roots := #[("lean", sysroot)] ++ pins.map fun pin => (pin.origin, pin.directory)
  (← getEnv).allImportedModuleNames.mapM fun mod => do
    let path := (← IO.FS.realPath (← findOLean mod)).toString
    return roots.findSome? fun (origin, root) =>
      if path.startsWith (root ++ "/") then some origin else none

private def constantOrigin (origins : Array (Option String)) (name : Name) : MetaM (Option String) := do
  let some index := (← getEnv).getModuleIdxFor? name
    | throwError "No imported module defines {name}."
  return origins[index.toNat]!

private def definingModule (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.allImportedModuleNames[index.toNat]?

private def checkModule (modules : Array Name) (name : Name) : MetaM Name := do
  let some mod := definingModule (← getEnv) name
    | throwError "No imported module defines {name}."
  unless modules.contains mod do
    throwError "Add {mod}, the defining module of {name}, to lean.modules."
  return mod

/-! ## Canonical serialization

Each declaration is written as a string that determines its kernel meaning:
binder names, binder annotations, and metadata are dropped, names and string
literals carry their byte length, and every other field has a fixed arity. -/

private def tagged (acc text : String) : String :=
  acc ++ s!"{text.utf8ByteSize}:" ++ text

private def serName (acc : String) (name : Name) : String :=
  tagged acc (toString name)

private def serNames (acc : String) (names : List Name) : String :=
  names.foldl serName (acc ++ s!"{names.length};")

private partial def serLevel (acc : String) : Level → String
  | .zero => acc ++ "z"
  | .succ l => serLevel (acc ++ "s") l
  | .max a b => serLevel (serLevel (acc ++ "m") a) b
  | .imax a b => serLevel (serLevel (acc ++ "i") a) b
  | .param name => serName (acc ++ "p") name
  | .mvar _ => acc ++ "?"

private partial def serExpr (acc : String) : Expr → String
  | .bvar i => acc ++ s!"b{i};"
  | .fvar _ | .mvar _ => acc ++ "?"
  | .sort l => serLevel (acc ++ "S") l
  | .const name levels => levels.foldl serLevel (serName (acc ++ "C") name ++ s!"{levels.length};")
  | .app f a => serExpr (serExpr (acc ++ "A") f) a
  | .lam _ type body _ => serExpr (serExpr (acc ++ "L") type) body
  | .forallE _ type body _ => serExpr (serExpr (acc ++ "P") type) body
  | .letE _ type value body _ => serExpr (serExpr (serExpr (acc ++ "E") type) value) body
  | .lit (.natVal n) => acc ++ s!"N{n};"
  | .lit (.strVal s) => tagged (acc ++ "T") s
  | .mdata _ e => serExpr acc e
  | .proj struct index e => serExpr (serName (acc ++ "J") struct ++ s!"{index};") e

private def flag (b : Bool) : String := if b then "1" else "0"

private def safetyTag : DefinitionSafety → String
  | .safe => "s"
  | .unsafe => "u"
  | .partial => "p"

private def quotTag : QuotKind → String
  | .type => "t"
  | .ctor => "c"
  | .lift => "l"
  | .ind => "i"

-- Serialized meaning of a declaration and the declarations it refers to
private def constantContent (info : ConstantInfo) : String × Array Name :=
  let typed := serExpr (serNames "" info.levelParams) info.type
  let (content, extra) : String × NameSet := match info with
    | .axiomInfo v => (s!"axiom{flag v.isUnsafe}" ++ typed, {})
    | .thmInfo _ => ("theorem" ++ typed, {})
    | .opaqueInfo v => (s!"opaque{flag v.isUnsafe}" ++ typed, {})
    | .quotInfo v => (s!"quotient{quotTag v.kind}" ++ typed, {})
    | .defnInfo v =>
      (serExpr (s!"definition{safetyTag v.safety}" ++ typed) v.value, v.value.getUsedConstantsAsSet)
    | .inductInfo v =>
      let header := s!"inductive{v.numParams};{v.numIndices};{v.numNested};" ++
        s!"{flag v.isRec}{flag v.isUnsafe}{flag v.isReflexive}"
      (serNames (serNames (header ++ typed) v.all) v.ctors, NameSet.ofList (v.all ++ v.ctors))
    | .ctorInfo v =>
      let header := s!"constructor{v.cidx};{v.numParams};{v.numFields};{flag v.isUnsafe}"
      (serName (header ++ typed) v.induct, NameSet.ofList [v.induct])
    | .recInfo v =>
      let header := s!"recursor{v.numParams};{v.numIndices};{v.numMotives};{v.numMinors};" ++
        s!"{flag v.k}{flag v.isUnsafe}"
      let body := v.rules.foldl (init := serNames (header ++ typed) v.all ++ s!"{v.rules.length};")
        fun acc rule => serExpr (serName acc rule.ctor ++ s!"{rule.nfields};") rule.rhs
      let refs := v.rules.foldl (init := NameSet.ofList v.all)
        fun refs rule => (refs.insert rule.ctor) ++ rule.rhs.getUsedConstantsAsSet
      (body, refs)
  (content, (info.type.getUsedConstantsAsSet ++ extra).toArray)

-- Local declarations reachable from the statements, with pinned ones named only
private def exportConstants (origins : Array (Option String)) (roots : Array Name) : MetaM (Array Json) := do
  let mut pending := roots
  let mut seen : NameSet := {}
  let mut records := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    match ← constantOrigin origins name with
    | some origin =>
      records := records.push (Json.mkObj [("name", toJson name), ("origin", toJson origin)])
    | none =>
      let (content, refs) := constantContent (← getConstInfo name)
      pending := pending ++ refs
      records := records.push (Json.mkObj [
        ("name", toJson name), ("content", toJson content), ("references", toJson refs)])
  return records

-- Source files of the local modules in the import closure
private def localSources (origins : Array (Option String)) : MetaM (Array Json) := do
  let searchPath ← getSrcSearchPath
  let modules := (← getEnv).allImportedModuleNames
  let mut records := #[]
  for index in [:modules.size] do
    if origins[index]!.isNone then
      let mod := modules[index]!
      let some path ← searchPath.findModuleWithExt "lean" mod
        | throwError "No source file for local module {mod} on LEAN_SRC_PATH."
      records := records.push (Json.mkObj [("module", toJson mod), ("path", toJson path.toString)])
  return records

/-! ## Statement nodes -/

-- Some flag when the type is a proposition or predicate, true when every binder is implicit
private partial def propositionFamily : Expr → Option Bool
  | .forallE _ _ body info => (propositionFamily body).map (· && !info.isExplicit)
  | .sort .zero => some true
  | .mdata _ e => propositionFamily e
  | _ => none

-- Whether a hypothesis that mentions this declaration must be a node or listed
private def isAssumedProposition (origins : Array (Option String)) (name : Name) : MetaM Bool := do
  let info ← getConstInfo name
  if info matches .thmInfo _ | .ctorInfo _ | .recInfo _ | .quotInfo _ then
    return false
  let some closed := propositionFamily info.type | return false
  if (← constantOrigin origins name).isNone then
    return true
  return closed && info matches .defnInfo _

private def expectedType (spec : ConstantInfo) : MetaM Expr := do
  unless (spec.value? (allowOpaque := true)).isSome do
    throwError "Specification {spec.name} must define a proposition."
  forallTelescopeReducing spec.type (whnfType := true) fun args result => do
    unless result == mkSort .zero do
      throwError "Specification {spec.name} must return Prop."
    mkForallFVars args (mkAppN (mkConst spec.name (spec.levelParams.map Level.param)) args)

private def sameSignature (proof spec : ConstantInfo) (expected : Expr) : MetaM Bool := do
  if proof.levelParams.length != spec.levelParams.length then
    return false
  withNewMCtxDepth do
    let levels ← mkFreshLevelMVars spec.levelParams.length
    unless ← isDefEq proof.type (expected.instantiateLevelParams spec.levelParams levels) do
      return false
    let assigned ← levels.mapM instantiateLevelMVars
    return proof.levelParams.all fun name => assigned.contains (.param name)

-- Statement text and the declarations its hypotheses mention, unfolding the
-- specification once and then only reducible definitions
private def statementHypotheses (spec : ConstantInfo) : MetaM (String × Array Name) := do
  let some value := spec.value? (allowOpaque := true)
    | throwError "Specification {spec.name} must define a proposition."
  forallTelescope spec.type fun params _ => do
    withReducible <| forallTelescopeReducing (value.beta params) (whnfType := true) fun hyps conclusion => do
      let binders := params ++ hyps
      let mut refs : NameSet := {}
      for binder in binders do
        let type ← inferType binder
        if ← isProp type then
          refs := refs ++ type.getUsedConstantsAsSet
      let expanded ← mkForallFVars binders conclusion
      return ((← ppExpr expanded).pretty, refs.toArray)

private def describeNode (origins : Array (Option String)) (modules : Array Name) (node : Node) : MetaM Json := do
  let spec ← getConstInfo node.statement
  let specModule ← checkModule modules spec.name
  let expected ← expectedType spec
  let (statement, hypothesisRefs) ← statementHypotheses spec
  let propositions ← hypothesisRefs.filterM (isAssumedProposition origins)
  let mut axioms := NameSet.ofList (← collectAxioms spec.name).toList
  let mut witnessType : Option String := none
  let mut witnessModule : Option Name := none
  if let some name := node.witness then
    let proof ← getConstInfo name
    witnessModule := some (← checkModule modules name)
    unless (proof.value? (allowOpaque := true)).isSome do
      throwError "Witness {name} has no compiled proof body."
    unless ← sameSignature proof spec expected do
      throwError "Witness {name} has type {proof.type}, expected {expected}."
    axioms := axioms ++ NameSet.ofList (← collectAxioms name).toList
    witnessType := some (← ppExpr proof.type).pretty
  return Json.mkObj [
    ("id", toJson node.id),
    ("statement", toJson spec.name),
    ("statement_type", toJson statement),
    ("statement_module", toJson specModule),
    ("witness", toJson node.witness),
    ("witness_type", toJson witnessType),
    ("witness_module", toJson witnessModule),
    ("hypothesis_references", toJson hypothesisRefs),
    ("hypothesis_propositions", toJson propositions),
    ("axioms", toJson axioms.toArray)]

private def exportReferences (env : Environment) (data : ExportInput) : MetaM (Array Json) := do
  let selected := env.allImportedModuleNames.map data.modules.contains
  let inScope := fun name => (env.getModuleIdxFor? name).any fun index => selected[index.toNat]!
  let mut pending := data.nodes.filterMap (·.witness)
  let mut seen : NameSet := {}
  let mut records := #[]
  while let some name := pending.back? do
    pending := pending.pop
    if seen.contains name then continue
    seen := seen.insert name
    let info ← getConstInfo name
    let valueRefs := ((info.value? (allowOpaque := true)).map Expr.getUsedConstants).getD #[]
    let valueRefs := valueRefs.filter inScope
    let typeRefs := info.type.getUsedConstants.filter inScope
    pending := pending ++ valueRefs ++ typeRefs
    records := records.push (Json.mkObj [
      ("name", toJson name),
      ("value_references", toJson valueRefs),
      ("type_references", toJson typeRefs)])
  return records

run_cmd liftTermElabM do
  let some directory ← IO.getEnv "PROOF_GRAPH_EXPORT_DIR"
    | throwError "Run the exporter through proof_graph.py."
  let directory := System.FilePath.mk directory
  let input ← IO.FS.readFile (directory / "input.json")
  let .ok (data : ExportInput) := Json.parse input >>= fromJson?
    | throwError "Invalid exporter input."
  let origins ← moduleOrigins data.pinned
  let nodes ← data.nodes.mapM fun node => describeNode origins data.modules node
  let references ← exportReferences (← getEnv) data
  let constants ← exportConstants origins (data.nodes.map (·.statement))
  let sources ← localSources origins
  let output := Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("lean_githash", toJson Lean.githash),
    ("nodes", toJson nodes),
    ("declarations", toJson references),
    ("constants", toJson constants),
    ("sources", toJson sources)]
  IO.FS.writeFile (directory / "compiled.json") output.compress
