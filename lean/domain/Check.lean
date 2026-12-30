import SzegoDomain
import Lean.Util.CollectAxioms

/-! Run after building SzegoDomain with Lean 4.36.0. Display the assumptions,
then check every declaration from either of the two project libraries. -/

open Szego.Geometry

#print Para.MainTwo.Classification
#check Para.MainTwo.bounded_open
#check Para.MainTwo.classification
#check Para.MainTwo.plane
#check Para.MainTwo.interior_equations
#check Para.fixed_solution
#check KS.singular_reproduction
#check KS.one_column_real
#check Para.bad_datum

#print axioms Para.MainTwo.bounded_open
#print axioms Para.MainTwo.plane
#print axioms Para.MainTwo.interior_equations
#print axioms KS.one_column_real

open Lean in
set_option maxHeartbeats 0 in
run_cmd do
  let env ← getEnv
  let mut shared : Nat := 0
  let mut domain : Nat := 0
  let mut count : Nat := 0
  let mut used : NameSet := {}
  -- Lean generates these two runtime constructor tags for inductive types.
  -- Include them in the same axiom traversal as all other declarations.
  let tags := #[`Szego.Geometry.Para.Side.ctorIdx._impl,
                `Szego.Geometry.Para.Covariance.Lift.ctorIdx._impl]
  for mod in env.header.moduleNames, data in env.header.moduleData do
    if (`SzegoDomain).isPrefixOf mod then
      domain := domain + 1
    else if (`Szego).isPrefixOf mod then
      shared := shared + 1
    else
      continue
    for decl in data.constants do
      if decl.isUnsafe && !tags.contains decl.name then
        throwError "unexpected unsafe declaration {decl.name}"
      if let .axiomInfo _ := decl then throwError "axiom declaration {decl.name}"
      for a in ← collectAxioms decl.name do
        unless #[``propext, ``Classical.choice, ``Quot.sound].contains a do
          throwError "{decl.name} depends on unexpected axiom {a}"
        used := used.insert a
      count := count + 1
  unless shared == 27 && domain == 557 && count > 0 do
    throwError "expected 27 shared and 557 domain modules, found {shared} and {domain}"
  logInfo m!"Checked {count} declarations from {shared + domain} modules. Axioms {used.toList}."
