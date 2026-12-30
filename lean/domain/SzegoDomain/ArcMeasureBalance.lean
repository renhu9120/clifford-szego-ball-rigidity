import SzegoDomain.ArcMeasureDivergence

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


lemma periodic_primitive (hg : ContDiff ℝ 1 G) (hp : Function.Periodic G T)
    (hz : (∫ t in (0:ℝ)..T, G t) = 0) :
    ∃ H : ℝ → ℝ, ContDiff ℝ 2 H ∧ Function.Periodic H T ∧ ∀ t, HasDerivAt H (G t) t := by
  let H (s : ℝ) := ∫ t in (0:ℝ)..s, G t
  have hd (t : ℝ) : HasDerivAt H (G t) t :=
    intervalIntegral.integral_hasDerivAt_right (hg.continuous.intervalIntegrable _ _)
      (hg.continuous.stronglyMeasurableAtFilter _ _) hg.continuous.continuousAt
  refine ⟨H,?_,?_,hd⟩
  · rw [show (2:ℕ∞ω) = 1+1 by norm_num,contDiff_succ_iff_deriv]
    exact ⟨fun t => (hd t).differentiableAt,by simp,
      by rw [show deriv H = G from funext fun t => (hd t).deriv]; exact hg⟩
  · intro t
    unfold H
    have hh := intervalIntegral.integral_comp_add_right (a := 0) (b := t) G T
    simp only [hp _,zero_add] at hh
    rw [← intervalIntegral.integral_add_adjacent_intervals (b := T)
      (hg.continuous.intervalIntegrable _ _) (hg.continuous.intervalIntegrable _ _),hz,zero_add,hh]

lemma Orbit.mean_zero (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) {f : E → ℝ} (hf : ContDiff ℝ 1 f)
    (hz : (∫ t in (0:ℝ)..T, f (γ t)) = 0) :
    (∫ x in range γ, f x ∂Ω.surfaceMeasure) = 0 := by
  obtain ⟨G,hG,hp',hd⟩ := periodic_primitive
    (hf.comp (h.smooth.of_le (by simp))) (hp.comp f) hz
  obtain ⟨F,hF,he⟩ := h.extend hT hp hi hp' hG
  refine Eq.trans (setIntegral_congr_fun h.piece.compact.measurableSet ?_) (h.integral_deriv hF)
  rintro _ ⟨t,rfl⟩
  have hw := ((hF.differentiable (by norm_num) _).hasFDerivAt.comp_hasDerivAt t (h.velocity t))
  rw [he] at hw
  exact (hd _).unique hw

theorem Orbit.balance_smooth (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (f : E → ℝ) (hf : ContDiff ℝ 1 f) :
    Ω.surfaceMeasure.real (range γ) * (∫ t in (0:ℝ)..T, f (γ t)) =
      T * (∫ x in range γ, f x ∂Ω.surfaceMeasure) := by
  let c := (∫ t in (0:ℝ)..T, f (γ t))/T
  have hz : (∫ t in (0:ℝ)..T, f (γ t) - c) = 0 := by
    rw [intervalIntegral.integral_sub (f := fun t => f (γ t)) (g := fun _ => c) (hf.continuous.comp h.continuous |>.intervalIntegrable _ _)
      (continuous_const.intervalIntegrable _ _),intervalIntegral.integral_const,
      sub_zero,smul_eq_mul]
    unfold c;field_simp;ring
  have hh := h.mean_zero hT hp hi (f := fun x => f x - c) (hf.sub contDiff_const) hz
  rw [integral_sub (hf.continuous.continuousOn.integrableOn_compact h.piece.compact)
    (integrable_const _),setIntegral_const,smul_eq_mul] at hh
  rw [sub_eq_zero.mp hh]
  unfold c;field_simp


end Szego.Geometry.Para.Plane.Flow
