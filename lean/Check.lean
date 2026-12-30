import Szego
import Lean.Util.CollectAxioms

/-! Check the shared library with Lean 4.28.0. These lemmas are also
imported by the smooth-domain project. Run that project's Check.lean
with Lean 4.36.0 to inspect the main theorems. -/

#check Szego.strict_interpolation
#check Szego.first_order
#check Szego.multiplier_affine
#check Szego.orthogonal_commutation
#check Szego.Geometry.constant_column_ball
#print axioms Szego.first_order
#print axioms Szego.Geometry.constant_column_ball

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut modules := 0
  let mut roots : Array Name := #[]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    unless (`Szego).isPrefixOf mod do continue
    modules := modules + 1
    for decl in data.constants do
      if decl.isUnsafe then throwError "unsafe declaration {decl.name}"
      if let .axiomInfo _ := decl then throwError "axiom declaration {decl.name}"
      roots := roots.push decl.name
  unless modules == 27 && !roots.isEmpty do
    throwError "expected 27 shared modules, found {modules}"
  -- Share one visited set across all roots, including generated declarations.
  let visit : CollectAxioms.M Unit := roots.forM CollectAxioms.collect
  let used := ((visit.run env).run {}).2.axioms
  for a in used do
    unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
      throwError "unexpected axiom {a}"
  logInfo m!"Checked {roots.size} declarations from {modules} modules. Axioms {used.toList}."
