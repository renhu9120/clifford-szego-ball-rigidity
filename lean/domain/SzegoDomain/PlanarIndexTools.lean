import SzegoDomain.PointMass
import SzegoDomain.BellProfileChoice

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

def energy (F : E → ℂ) (x : E) := ‖F x‖^2
def logFlux (Ω : SmoothDomain 2) (H : E → ℂ) := outward Ω (Real.log ∘ energy H)

lemma energy_reg (hs : ContDiffOn ℝ ∞ H (closure Ω.inner)) : Regular Ω (energy H) :=
  (hs.norm_sq ℝ).of_le (by simp)

lemma out_add (hx : x ∈ closure Ω.inner) (hf : Regular Ω f) (hg : Regular Ω g) :
    outward Ω (f+g) x = outward Ω f x + outward Ω g x := by
  have dF := (hf.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  have dG := (hg.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  unfold outward Counting.diff
  rw [(dF.add dG).fderivWithin (unique_closure _ _ hx),add_apply]

lemma out_const_mul (hx : x ∈ closure Ω.inner) (hf : Regular Ω f) (b : ℝ) :
    outward Ω (fun y => b * f y) x = b * outward Ω f x := by
  have dF := (hf.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  unfold outward Counting.diff
  rw [(dF.const_mul b).fderivWithin (unique_closure _ _ hx),smul_apply,smul_eq_mul]

lemma out_mul (hx : x ∈ closure Ω.inner) (hf : Regular Ω f) (hg : Regular Ω g) :
    outward Ω (f*g) x = f x * outward Ω g x + g x * outward Ω f x := by
  have dF := (hf.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  have dG := (hg.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  unfold outward Counting.diff
  rw [(dF.mul dG).fderivWithin (unique_closure _ _ hx),add_apply,smul_apply,smul_apply,
    smul_eq_mul,smul_eq_mul]

lemma out_log (hx : x ∈ closure Ω.inner) (hf : Regular Ω f) (hn : f x ≠ 0) :
    outward Ω (Real.log ∘ f) x = (f x)⁻¹ * outward Ω f x := by
  have dF := (hf.differentiableOn (by norm_num) _ hx).hasFDerivWithinAt
  unfold outward Counting.diff
  rw [Function.comp_def,(dF.log hn).fderivWithin (unique_closure _ _ hx),smul_apply,smul_eq_mul]

lemma energy_ne (hn : H x ≠ 0) : energy H x ≠ 0 :=
  pow_ne_zero _ (norm_ne_zero_iff.mpr hn)

lemma logFlux_int (hs : ContDiffOn ℝ ∞ H (closure Ω.inner)) (hn : ∀ y ∈ Ω.boundary, H y ≠ 0) :
    Integrable (logFlux Ω H) Ω.surfaceMeasure := by
  apply Ω.integrable_of_continuousOn
  have hf := energy_reg hs
  have hc := (hf.continuousOn.mono (wall_closure Ω)).inv₀ (fun y hy => energy_ne (hn y hy))
  exact (hc.mul (outward_cont hf)).congr fun _ hx =>
    out_log (wall_closure _ hx) hf (energy_ne (hn _ hx))

theorem logFlux_zero (hs : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hh : ∀ z ∈ domain Ω, DifferentiableAt ℂ (H ∘ point) z)
    (hn : ∀ y ∈ closure Ω.inner, H y ≠ 0) :
    (∫ y, logFlux Ω H y ∂Ω.surfaceMeasure) = 0 := by
  have hl : Regular Ω (Real.log ∘ energy H) :=
    fun y hy => ((energy_reg hs) _ hy).log (energy_ne (hn y hy))
  rw [logFlux,← gauss hl]
  have he : EqOn (Counting.Δ Ω (Real.log ∘ energy H)) (fun _ => 0) Ω.inner := by
    intro y hy
    rw [lap_inner hl hy]
    exact (log_profile hs hh hy (pow_pos (norm_pos_iff.mpr (hn _ (subset_closure hy))) 2)).2
  rw [setIntegral_congr_fun Ω.isOpen_inner.measurableSet he,integral_zero]


end Szego.Geometry.Para.Plane
