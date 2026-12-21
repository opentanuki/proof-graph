-- A plain Lean file loads the private bodies needed for reference inspection.
-- PROJECT_IMPORTS
import Lean

open Lean Meta Elab Command

set_option maxRecDepth 4096
set_option maxHeartbeats 0
set_option pp.proofs true
set_option pp.universes true

private structure Claim where
  id : String
  statement : Name
  witness : Option Name
  deriving FromJson

private structure ExportInput where
  modules : Array Name
  claims : Array Claim
  deriving FromJson

private def definingModule (env : Environment) (name : Name) : Option Name := do
  let index ← env.getModuleIdxFor? name
  env.allImportedModuleNames[index.toNat]?

private def checkModule (modules : Array Name) (name : Name) : MetaM Name := do
  let some mod := definingModule (← getEnv) name
    | throwError "No imported module defines {name}."
  unless modules.contains mod do
    throwError "Add {mod}, the defining module of {name}, to lean.modules."
  return mod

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

private def describeClaim (modules : Array Name) (claim : Claim) : MetaM Json := do
  let spec ← getConstInfo claim.statement
  let specModule ← checkModule modules spec.name
  let expected ← expectedType spec
  let (statement, premiseRefs) ← forallTelescopeReducing expected (whnfType := true) fun params conclusion => do
    let mut refs : NameSet := {}
    for param in params do
      let type ← inferType param
      if ← isProp type then
        refs := refs ++ type.getUsedConstantsAsSet
    let expanded ← mkForallFVars params conclusion
    return ((← ppExpr expanded).pretty, refs.toArray)
  let mut axioms := NameSet.ofList (← collectAxioms spec.name).toList
  let mut witnessType : Option String := none
  let mut witnessModule : Option Name := none
  if let some name := claim.witness then
    let proof ← getConstInfo name
    witnessModule := some (← checkModule modules name)
    unless (proof.value? (allowOpaque := true)).isSome do
      throwError "Witness {name} has no compiled proof body."
    unless ← sameSignature proof spec expected do
      throwError "Witness {name} has type {proof.type}, expected {expected}."
    axioms := axioms ++ NameSet.ofList (← collectAxioms name).toList
    witnessType := some (← ppExpr proof.type).pretty
  return Json.mkObj [
    ("id", toJson claim.id),
    ("statement", toJson spec.name),
    ("statement_type", toJson statement),
    ("statement_module", toJson specModule),
    ("witness", toJson claim.witness),
    ("witness_type", toJson witnessType),
    ("witness_module", toJson witnessModule),
    ("premise_references", toJson premiseRefs),
    ("axioms", toJson axioms.toArray)]

private def exportReferences (env : Environment) (data : ExportInput) : MetaM (Array Json) := do
  let selected := env.allImportedModuleNames.map data.modules.contains
  let inScope := fun name => (env.getModuleIdxFor? name).any fun index => selected[index.toNat]!
  let mut pending := data.claims.filterMap (·.witness)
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
  let claims ← data.claims.mapM fun claim => describeClaim data.modules claim
  let references ← exportReferences (← getEnv) data
  let output := Json.mkObj [
    ("lean_version", toJson Lean.versionString),
    ("claims", toJson claims),
    ("declarations", toJson references)]
  IO.FS.writeFile (directory / "compiled.json") output.compress
