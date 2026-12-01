import Lean
import Parcet

/-!
Use Lean's kernel-environment collector on every safe declaration defined in
an imported Parcet module, including private declarations and definitions.
Unsafe compiler declarations are not audit roots. Every axiom reachable
from a root is checked. Keep the visited set between roots so common
dependencies are traversed once.
-/

open Lean in
run_cmd do
  let env ← getEnv
  let modules := env.allImportedModuleNames
  let allowed : Array Name := #[`propext, `Classical.choice, `Quot.sound]
  let mut auditState : CollectAxioms.State := {}
  let mut declarations := 0
  let mut theorems := 0
  for (name, info) in env.constants.toList do
    let some index := env.getModuleIdxFor? name | continue
    let moduleName := modules[index.toNat]!
    unless (`Parcet).isPrefixOf moduleName do
      continue
    if info.isUnsafe then
      continue
    let previousSize := auditState.axioms.size
    let (_, nextState) := ((CollectAxioms.collect name).run env).run auditState
    for axiomName in nextState.axioms.extract previousSize nextState.axioms.size do
      unless allowed.contains axiomName do
        throwError "Axiom audit failed: {name} in {moduleName} depends on {axiomName}"
    auditState := nextState
    declarations := declarations + 1
    if info.isTheorem then
      theorems := theorems + 1
  if theorems == 0 then
    throwError "Axiom audit failed: no project theorems were found"
  let projectModules := modules.filter ((`Parcet).isPrefixOf ·)
  logInfo m!"Audited {declarations} safe declarations ({theorems} theorems) in {projectModules.size} project modules."
  logInfo m!"Axioms used: {auditState.axioms.qsort Name.lt |>.toList}"

#check Parcet.GroupTrace.d025_canonical_comparison
#print axioms Parcet.GroupTrace.d025_canonical_comparison
#print axioms Parcet.GroupTrace.d025_canonical_four_comparison
#print axioms Parcet.GroupTrace.d025_canonical_fourThird_comparison
#print axioms Parcet.GroupTrace.canonicalFourierCbNorm_le_localSchur
#print axioms Parcet.GroupTrace.representedFullDualFourierCbNorm_le_localSchur
