import SzegoDomain.TurningCurvature

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma continuous_curvature (h : Orbit Ω γ) :
    Continuous (fun t => curvature Ω (γ t)) := by
  rw [continuous_iff_continuousAt]
  intro t
  have hn := normal_regular (h.wall t)
  have ht : ContinuousAt (fun s => tangent Ω (γ s)) t :=
    quarter.continuous.continuousAt.comp (hn.continuousAt.comp h.continuous.continuousAt)
  have hf := (hn.continuousAt_fderiv (by simp)).comp h.continuous.continuousAt
  exact ht.inner (hf.clm_apply ht)

lemma flux_integrable (h : Orbit Ω γ) (a b : ℝ) :
    IntervalIntegrable (fun s => flux Ω.normal (γ 0) (γ s) 2) volume a b := by
  obtain ⟨r,hr⟩ := smooth_rolling Ω
  have hc : Continuous (fun t => Ω.normal (γ t)) :=
    continuous_iff_continuousAt.mpr fun t =>
      (normal_regular (h.wall t)).continuousAt.comp h.continuous.continuousAt
  have ht := (continuous_const (y := γ 0)).sub h.continuous
  have hm : Measurable (fun s => flux Ω.normal (γ 0) (γ s) 2) :=
    (hc.inner ht).measurable.div (ht.norm.pow 2).measurable
  refine (intervalIntegrable_const (c := (2*r)⁻¹)).mono_fun' hm.aestronglyMeasurable ?_
  refine Eventually.of_forall fun s => ?_
  have hw (s) : γ s ∈ frontier Ω.inner := by rw [Ω.frontier_inner];exact h.wall s
  have hh := hr.chord Ω.isOpen_inner (hw s) (hw 0)
  dsimp only [flux]
  rw [Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖γ 0-γ s‖)]
  have hp := hr.pos
  by_cases hz : γ 0 = γ s
  · rw [hz,sub_self,norm_zero,zero_pow (by decide : 2 ≠ 0),div_zero]
    positivity
  exact (div_le_iff₀ (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hz)) _)).mpr hh

/-- Curvature and the flux based at a point of the same component, integrated
over one positive arclength period. The convention at either endpoint
does not enter the differentiation on the open interval. -/
theorem turning (h : Orbit Ω γ) (hT : 0 < T)
    (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    (∫ s in (0:ℝ)..T, curvature Ω (γ s)) =
      -2 * (∫ s in (0:ℝ)..T, flux Ω.normal (γ 0) (γ s) 2) := by
  have he : Function.Periodic (path γ) T := fun x => congrArg point.symm (hp x)
  have hj : InjOn (path γ) (Ico 0 T) :=
    fun _ hx _ hy heq => hi hx hy (point.symm.injective heq)
  have hv := turning_identity (path_smooth h) hT he hj (path_regular h)
    (C := fun s => curvature Ω (γ s)) (H := fun s => -flux Ω.normal (γ 0) (γ s) 2)
    (fun s _ => angular_curvature h s) (fun s _ => angular_flux h s)
    ((continuous_curvature h).intervalIntegrable 0 T) (flux_integrable h 0 T).neg
  rw [intervalIntegral.integral_neg,mul_neg,← neg_mul] at hv
  exact hv


end Szego.Geometry.Para.Plane.Turning
