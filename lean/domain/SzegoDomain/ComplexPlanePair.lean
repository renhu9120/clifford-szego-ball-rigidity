import SzegoDomain.ComplexPlaneEquation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

lemma number_inv (u : Cl 1) : number (Ring.inverse u) = (number u)⁻¹ := by
  rw [map_ringInverse,Ring.inverse_eq_inv]

lemma number_para (x : E) : number (regPara 1 x) = point.symm x := by
  obtain ⟨z,rfl⟩ := point.surjective x
  rw [para_point,number_fromC,LinearIsometryEquiv.symm_apply_apply]

lemma bladeEmpty : bladeBasis 1 ∅ = 1 := by simp [bladeBasis_apply,word]

lemma bladeSingle : bladeBasis 1 {0} = J := by simp [bladeBasis_apply,word,J]

lemma repr_complex (z : ℂ) :
    (bladeBasis 1).repr (fromC z) =
      z.re • Finsupp.single ∅ 1 + z.im • Finsupp.single {0} 1 := by
  rw [fromC_apply,← bladeEmpty,← bladeSingle,map_add,map_smul,map_smul,
    Module.Basis.repr_self,Module.Basis.repr_self]

theorem pair_number (u v : Cl 1) : coefficientPair u v = ⟪number u, number v⟫ := by
  obtain ⟨z,rfl⟩ := fromC_bijective.2 u
  obtain ⟨w,rfl⟩ := fromC_bijective.2 v
  rw [number_fromC,number_fromC,coefficientPair,real_inner_eq_re_inner ℂ,RCLike.inner_apply]
  have hu : (Finset.univ : Finset (Finset (Fin 1))) = {∅,{0}} := by decide
  rw [hu,Finset.sum_insert (by simp),Finset.sum_singleton,repr_complex,repr_complex]
  change _ = (w*conj z).re
  simp
  ring

lemma pair_sq (u : Cl 1) : coefficientPair u u = ‖number u‖^2 := by
  rw [pair_number,real_inner_self_eq_norm_sq]

lemma sphere_two : sphereArea 2 = 2 * Real.pi := by
  simpa using sphereArea_add_self (k := 1) (by decide)

lemma inv_number (x : E) :
    number (Covariance.invFactor x) = (point.symm x)⁻¹ := by
  rw [Covariance.invFactor,map_smul,number_bar,number_para,Complex.real_smul,
    Complex.inv_def,Complex.normSq_eq_norm_sq,LinearIsometryEquiv.norm_map,mul_comm]

lemma fundamental_data (a x : E) :
    poleData 1 a x = (sphereArea 2)⁻¹ • Covariance.invFactor (x-a) := by
  have h := Covariance.invFactor_lift .left (x-a)
  rw [toLeft,cauchy,sub_zero] at h
  rw [poleData,Function.comp_apply,fundamental,cauchy,← h,map_smul,decode_encode]

theorem pole_number (a x : E) :
    number (poleData 1 a x) = (↑((2 * Real.pi)⁻¹) : ℂ) * (point.symm x - point.symm a)⁻¹ := by
  rw [fundamental_data,map_smul,inv_number,Complex.real_smul,sphere_two,map_sub]


end Szego.Geometry.Para.Plane
