import SzegoDomain.DirectExpansionScale

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def leading (z : W) := (sphereArea (n+1) * ‖z‖^(n-1)) • regPara n z

def remainderField (ha : a ∈ D.inner) :=
  decode n ∘ rightField D 0 (regularRightTrace D 0 ha)

def leadingAt (a x : W) := leading (x-a)

def denominator (ha : a ∈ D.inner) (x : W) :=
  1 - leadingAt a x * remainderField ha x

def correction (ha : a ∈ D.inner) (x : W) :=
  Ring.inverse (rightKernel D ha x) - leadingAt a x

lemma leading_scale (hn : 1 < n) {t : ℝ} (ht : 0 < t) (z : W) :
    leading (t • z) = t^n • leading z := by
  rw [leading,leading,norm_smul,Real.norm_of_nonneg ht.le,map_smul,mul_pow,
    smul_smul,smul_smul]
  congr 1
  rw [show t^n = t^(n-1)*t by rw [← pow_succ,Nat.sub_add_cancel (by omega)]]
  ring

lemma leading_pole (hn : 1 < n) (hx : x ≠ a) :
    leadingAt a x * poleData n a x = 1 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hs := sphereArea_pos (Nat.succ_pos n)
  have he := invFactor_lift .left (x-a)
  rw [toLeft,cauchy,sub_zero] at he
  rw [poleData,Function.comp_apply,fundamental,cauchy,← he,map_smul,decode_encode]
  apply reverse_inverse
  rw [leadingAt,leading,invFactor,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,
    norm_para,smul_smul,smul_smul,smul_smul]
  have h1 : ‖x-a‖^(n+1) = ‖x-a‖^(n-1)*‖x-a‖^2 := by
    rw [← pow_add,show n-1+2=n+1 by omega]
  rw [h1]
  conv_rhs => rw [← one_smul ℝ (1:Cl n)]
  congr 1
  field_simp

lemma factor_right (hn : 1 < n) (ha : a ∈ D.inner) (hx : x ≠ a) :
    leadingAt a x * rightKernel D ha x = denominator ha x := by
  have he : rightKernel D ha x = poleData n a x - remainderField ha x := by
    rw [rightKernel,Function.comp_apply,garabedian,map_sub];rfl
  rw [he,mul_sub,leading_pole hn hx,denominator]

lemma denominator_near (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝 a, IsUnit (denominator ha x) := by
  have hR : ContinuousAt (remainderField ha) a :=
    (decode n).continuous.continuousAt.comp (rightField_inner D 0 _ ha).1.continuousAt
  have hL : Continuous (leadingAt a) := by
    unfold leadingAt leading
    fun_prop
  have hc : ContinuousAt (denominator ha) a :=
    (continuousAt_const (y := (1:Cl n))).sub ((hL.continuousAt (x := a)).mul hR)
  have he : denominator ha a = 1 := by
    simp [denominator,leadingAt,leading]
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hu : IsUnit (denominator ha a) := by rw [he];exact isUnit_one
  exact hc.eventually (Units.isOpen.mem_nhds hu)

theorem inverse_formula (hn : 1 < n) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, IsUnit (rightKernel D ha x) ∧
      Ring.inverse (rightKernel D ha x) = Ring.inverse (denominator ha x) * leadingAt a x := by
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (denominator_near ha)]
    with x hx hu
  have he : (Ring.inverse (denominator ha x) * leadingAt a x) * rightKernel D ha x = 1 := by
    rw [mul_assoc,factor_right hn ha hx,Ring.inverse_mul_cancel _ hu]
  exact inverse_pair (reverse_inverse he)

theorem correction_formula (hn : 1 < n) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, correction ha x = Ring.inverse (denominator ha x) *
      (leadingAt a x * remainderField ha x) * leadingAt a x := by
  filter_upwards [inverse_formula hn ha,mem_nhdsWithin_of_mem_nhds (denominator_near ha)]
    with x hx hu
  have he : leadingAt a x * remainderField ha x = 1 - denominator ha x :=
    (sub_sub_cancel 1 _).symm
  rw [correction,hx.2,he,mul_sub,mul_one,Ring.inverse_mul_cancel _ hu,sub_mul,one_mul]


end Szego.Geometry.Para.Direct
