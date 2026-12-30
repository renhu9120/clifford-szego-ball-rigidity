import SzegoDomain.BellFamilyComparison

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

def poleBell (hp : p ∈ Ω.inner) (c : ℂ) (x : E) : ℂ :=
  (point.symm x - point.symm p) * number (closed Ω hp x) - c * number (divisor hp x)

lemma poleBell_smooth (hp : p ∈ Ω.inner) (c : ℂ) :
    ContDiffOn ℝ ∞ (poleBell hp c) (closure Ω.inner) :=
  ((point.symm.toContinuousLinearEquiv.contDiff.contDiffOn.sub contDiffOn_const).mul
    (numberL.contDiff.comp_contDiffOn (kernel_regularity (by decide) hp))).sub
    (contDiffOn_const.mul (numberL.contDiff.comp_contDiffOn (divisor_smooth hp)))

lemma poleBell_at (hp : p ∈ Ω.inner) (c : ℂ) : poleBell hp c p = -(c*residue) := by
  rw [poleBell,sub_self,zero_mul,zero_sub,divisor_number,den_at]

lemma poleBell_ne (hp : p ∈ Ω.inner) {c : ℂ} (hc : ‖c‖ = 1) :
    poleBell hp c p ≠ 0 := by
  rw [poleBell_at]
  exact neg_ne_zero.mpr (mul_ne_zero (norm_ne_zero_iff.mp (hc.trans_ne one_ne_zero)) residue_ne)

lemma poleBell_eq (hp : p ∈ Ω.inner) (c : ℂ) (hx : x ≠ p) :
    poleBell hp c x = (point.symm x - point.symm p) * bellValue hp c x := by
  rw [poleBell,bell_eval,S,value_point,divisor_number,den_eq hp (point.symm.injective.ne hx)]
  ring

lemma poleBell_hol (hp : p ∈ Ω.inner) (c : ℂ) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (poleBell hp c ∘ point) z := by
  have he : poleBell hp c ∘ point = fun w => (w-point.symm p)*S hp w - c*den hp w := by
    funext w
    rw [Function.comp_apply,poleBell,divisor_number,LinearIsometryEquiv.symm_apply_apply]
    rfl
  rw [he]
  exact ((differentiableAt_id.sub_const _).mul (szego_hol hp hz)).sub ((den_hol hp hz).const_mul _)

theorem no_bell_iff (hp : p ∈ Ω.inner) : NoBellZeros hp ↔
    ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ Ω.inner, poleBell hp c x ≠ 0 := by
  constructor
  · intro h c hc x hx
    by_cases hn : x = p
    · rw [hn];exact poleBell_ne hp hc
    rw [poleBell_eq hp c hn]
    exact mul_ne_zero (sub_ne_zero.mpr (point.symm.injective.ne hn)) (h c hc x hx hn)
  · intro h c hc x hx hn he
    apply h c hc _ hx
    rw [poleBell_eq hp c hn,he,mul_zero]


end Szego.Geometry.Para.Plane
