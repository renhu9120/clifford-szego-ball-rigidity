import SzegoDomain.HardyReproduction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma mul_int {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {μ : Measure V} {f : V → B} (hf : Integrable f μ) (c : B) :
    (∫ y, f y * c ∂μ) = (∫ y, f y ∂μ) * c :=
  ((ContinuousLinearMap.mul ℝ B).flip c).integral_comp_comm hf

lemma int_mul {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] [CompleteSpace B]
    {μ : Measure V} {f : V → B} (hf : Integrable f μ) (c : B) :
    (∫ y, c * f y ∂μ) = c * (∫ y, f y ∂μ) :=
  (ContinuousLinearMap.mul ℝ B c).integral_comp_comm hf

lemma trace_mass (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner) :
    Integrable ((szegoTrace D ha).val : V → Ops d) D.surfaceMeasure ∧
    (∫ y, (szegoTrace D ha).val y ∂D.surfaceMeasure) = 1 := by
  have h := szego_reproduces D hd ha (fun _ => 1) (fun _ _ => contDiffAt_const)
    (fun _ _ => by simp [rightD,pd])
  simpa only [one_mul] using h

/-- Equality in a single column at the pole forces an a.e. constant
boundary column. No smoothness at the boundary is needed. -/
theorem pole_to_wall (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    (q : Ops d) (he : D.surfaceMeasure.real univ • (szegoKernel D ha a * q) = q) :
    ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y * q = szegoKernel D ha a * q := by
  let k := (szegoTrace D ha).val
  let c := szegoKernel D ha a * q
  let h := fun y => k y * q - c
  have hi : Integrable (k : V → Ops d) D.surfaceMeasure := (trace_mass D hd ha).1
  have hm : (∫ y, k y ∂D.surfaceMeasure) = 1 := (trace_mass D hd ha).2
  have hh : Integrable h D.surfaceMeasure := (hi.mul_const q).sub (integrable_const c)
  have h0 : (∫ y, h y ∂D.surfaceMeasure) = 0 := by
    unfold h
    rw [integral_sub (hi.mul_const q) (integrable_const c),mul_int hi,hm,one_mul,
      integral_const,show D.surfaceMeasure.real univ • c = q from he,sub_self]
  have ht : Integrable (fun y => trans d (k y)) D.surfaceMeasure := (trans d).integrable_comp hi
  have hv : (∫ y, trans d (k y) ∂D.surfaceMeasure) = 1 := by
    rw [(trans d).integral_comp_comm hi,hm]
    apply Model.basis_ext
    intro i j
    rw [trans_entry]
    simp [Model.basis,Pi.single_apply,eq_comm]
  have hdiag : (∫ y, trans d (k y) * k y ∂D.surfaceMeasure) = szegoKernel D ha a :=
    szego_diagonal D ha
  have hc := inner_integrable D k k
  have ha1 : Integrable (fun y => trans d (k y) * h y) D.surfaceMeasure := by
    simp only [h,mul_sub,← mul_assoc]
    exact (hc.mul_const q).sub (ht.mul_const c)
  have ha0 : (∫ y, trans d (k y) * h y ∂D.surfaceMeasure) = 0 := by
    simp only [h,mul_sub,← mul_assoc]
    rw [integral_sub (hc.mul_const q) (ht.mul_const c),mul_int hc,mul_int ht,
      hdiag,hv,one_mul,sub_self]
  have e (y) : trans d (h y) * h y =
      trans d q * (trans d (k y) * h y) - trans d c * h y := by
    change trans d (k y * q - c) * h y = _
    rw [map_sub,transpose_mul,sub_mul,mul_assoc]
  have h2 : Integrable (fun y => trans d (h y) * h y) D.surfaceMeasure := by
    simp_rw [e]
    exact (ha1.const_mul _).sub (hh.const_mul _)
  have hz : (∫ y, trans d (h y) * h y ∂D.surfaceMeasure) = 0 := by
    simp_rw [e]
    rw [integral_sub (ha1.const_mul _) (hh.const_mul _),int_mul ha1,int_mul hh,
      ha0,h0,mul_zero,mul_zero,sub_self]
  let P := axes_pairing d
  have hpos : 0 ≤ᶠ[ae D.surfaceMeasure] (fun y => P.sc (trans d (h y) * h y)) :=
    Eventually.of_forall fun _ => P.positive _
  have zero := (integral_eq_zero_iff_of_nonneg_ae hpos (P.sc.integrable_comp h2)).mp
    (by rw [P.sc.integral_comp_comm h2,hz,map_zero])
  filter_upwards [zero] with y hy
  exact sub_eq_zero.mp (P.definite (h y) hy)

end Szego.Geometry
