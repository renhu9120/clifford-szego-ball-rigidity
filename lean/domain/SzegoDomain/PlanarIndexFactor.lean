import SzegoDomain.PlanarIndexFinite

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

variable {f g : Space 2 → ℝ}

def powerFactor (x : E) (m : ℕ) (y : E) := (point.symm y-point.symm x)^m

lemma powerFactor_ne {x y : E} (h : y ≠ x) (m : ℕ) : powerFactor x m y ≠ 0 :=
  pow_ne_zero _ (sub_ne_zero.mpr (point.symm.injective.ne h))

lemma powerFactor_analytic (x : E) (m : ℕ) (z : ℂ) :
    AnalyticAt ℂ (powerFactor x m ∘ point) z := by
  have he : powerFactor x m ∘ point = fun w => (w-point.symm x)^m := by
    funext w;rw [Function.comp_apply,powerFactor,LinearIsometryEquiv.symm_apply_apply]
  rw [he]
  exact (analyticAt_id.fun_sub analyticAt_const).fun_pow _

theorem Counted.peel (h : Counted Ω H) (hx : x ∈ zeros Ω H) :
    ∃ G : E → ℂ, Counted Ω G ∧ G x ≠ 0 ∧ H = powerFactor x (order H x) * G := by
  classical
  let m := order H x
  let P := powerFactor x m
  have hu := analytic_coordinates h.hol _ ((mem_domain_iff _).mpr hx.1)
  obtain ⟨u,ha,hn,he⟩ := hu.analyticOrderAt_ne_top.mp (h.order_ne_top hx.1)
  let G (y : E) := if y = x then u (point.symm x) else H y / P y
  have hG : G x ≠ 0 := by simpa only [G,ite_true] using hn
  have heq : H = P * G := by
    funext y
    rw [Pi.mul_apply]
    by_cases hy : y = x
    · rw [hy,hx.2,show P x = 0 by unfold P; rw [powerFactor,sub_self,
        zero_pow (h.order_pos hx).ne'],zero_mul]
    · unfold G
      rw [ite_eq_right hy,mul_div_cancel₀ _ (powerFactor_ne hy m)]
  have hloc : G =ᶠ[𝓝 x] u ∘ point.symm := by
    filter_upwards [point.symm.continuous.continuousAt.tendsto.eventually he] with y hy
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply,smul_eq_mul] at hy
    unfold G
    split
    next h => rw [h];rfl
    next h =>
      rw [hy]
      exact mul_div_cancel_left₀ _ (powerFactor_ne h m)
  have away {y : E} (hy : y ≠ x) : G =ᶠ[𝓝 y] H / P :=
    (eventually_ne_nhds hy).mono fun w hw => ite_eq_right hw
  refine ⟨G,⟨h.connected,?_,?_,?_⟩,hG,heq⟩
  · intro y hy
    by_cases hn : y = x
    · subst y
      exact (((ha.restrictScalars (𝕜 := ℝ)).contDiffAt (n := ∞)).comp x
        point.symm.toContinuousLinearEquiv.contDiff.contDiffAt).congr_of_eventuallyEq hloc
        |>.contDiffWithinAt
    have hP : ContDiff ℝ ∞ P :=
      (point.symm.toContinuousLinearEquiv.contDiff.sub contDiff_const).pow m
    have hd : ContDiffWithinAt ℝ ∞ (H/P) (closure Ω.inner) y := by
      rw [div_eq_mul_inv]
      exact (h.regular _ hy).mul (hP.contDiffWithinAt.inv (powerFactor_ne hn m))
    exact hd.congr_of_eventuallyEq
      ((away hn).filter_mono nhdsWithin_le_nhds) (away hn).self_of_nhds
  · intro z hz
    by_cases hn : point z = x
    · have he : G ∘ point =ᶠ[𝓝 z] u := by
        have hv : Tendsto point (𝓝 z) (𝓝 x) := hn ▸ point.continuous.continuousAt.tendsto
        filter_upwards [hv.eventually hloc] with w hw
        rw [Function.comp_apply,hw,Function.comp_apply,LinearIsometryEquiv.symm_apply_apply]
      apply DifferentiableAt.congr_of_eventuallyEq _ he
      rw [← hn,LinearIsometryEquiv.symm_apply_apply] at ha
      exact ha.differentiableAt
    have hf := (h.hol z hz).div (powerFactor_analytic x m z).differentiableAt (powerFactor_ne hn m)
    exact hf.congr_of_eventuallyEq ((away hn).comp_tendsto point.continuous.continuousAt.tendsto)
  · intro y hy
    have ht := h.boundary y hy
    rw [heq,Pi.mul_apply] at ht
    exact right_ne_zero_of_mul ht


end Szego.Geometry.Para.Plane
