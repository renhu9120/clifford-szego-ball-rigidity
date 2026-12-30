import SzegoDomain.GradientMoments

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma scalar_times {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] {D : SmoothDomain d} {g : V → ℝ} {f : V → A}
    (hg : ContinuousOn g D.boundary) (hf : Integrable f D.surfaceMeasure) :
    Integrable (fun y => g y • f y) D.surfaceMeasure := by
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hg
  exact hf.bdd_smul C (SmoothDomain.aestronglyMeasurable_of_continuousOn hg)
    (D.ae_mem_boundary.mono fun y hy => hC y hy)

lemma radial_approx {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (D : SmoothDomain d) (hd : 0 < d) {z : V} (hz : z ∉ D.boundary)
    {g : V → A} (hi : Integrable g D.surfaceMeasure)
    (h : ∀ m : ℕ, (∫ y, (‖y-z‖^2)^m • g y ∂D.surfaceMeasure) = 0) :
    (∫ y, (‖y-z‖^d)⁻¹ • g y ∂D.surfaceMeasure) = 0 := by
  have hr : Continuous (fun y : V => ‖y-z‖^2) := by fun_prop
  have hs (p : Polynomial ℝ) :
      Integrable (fun y => p.eval (‖y-z‖^2) • g y) D.surfaceMeasure :=
    scalar_times (p.continuous.comp hr).continuousOn hi
  have hp (p : Polynomial ℝ) :
      (∫ y, p.eval (‖y-z‖^2) • g y ∂D.surfaceMeasure) = 0 := by
    induction p using Polynomial.induction_on' with
    | add p q h₁ h₂ =>
      simp_rw [Polynomial.eval_add,add_smul]
      rw [integral_add (hs p) (hs q),h₁,h₂,add_zero]
    | monomial m a =>
      simp_rw [Polynomial.eval_monomial,mul_smul]
      rw [integral_smul,h,smul_zero]
  obtain ⟨u,hu,hmin⟩ := D.isCompact_boundary.exists_isMinOn (D.boundary_nonempty hd) hr.continuousOn
  obtain ⟨v,_,hmax⟩ := D.isCompact_boundary.exists_isMaxOn (D.boundary_nonempty hd) hr.continuousOn
  let q := fun s : ℝ => (Real.sqrt s ^ d)⁻¹
  have hu' := norm_pos_iff.mpr (sub_ne_zero.mpr (show u ≠ z from fun he => hz (he ▸ hu)))
  have hq : ContinuousOn q (Icc (‖u-z‖^2) (‖v-z‖^2)) := by
    apply (Real.continuous_sqrt.pow d).continuousOn.inv₀
    intro s hs
    have hps : 0 < s := lt_of_lt_of_le (by positivity : 0 < ‖u-z‖^2) hs.1
    exact pow_ne_zero _ (Real.sqrt_pos.mpr hps).ne'
  have hw : ContinuousOn (fun y => (‖y-z‖^d)⁻¹) D.boundary :=
    (((continuous_id.sub continuous_const).norm.pow _).continuousOn.inv₀
      fun y hy => pow_ne_zero _ (norm_ne_zero_iff.mpr
        (sub_ne_zero.mpr (show y ≠ z from fun e => hz (e ▸ hy)))))
  have hlim (ε : ℝ) (hε : 0 < ε) :
      ‖∫ y, (‖y-z‖^d)⁻¹ • g y ∂D.surfaceMeasure‖ ≤ ε * ∫ y, ‖g y‖ ∂D.surfaceMeasure := by
    obtain ⟨p,hp'⟩ := exists_polynomial_near_of_continuousOn _ _ _ hq ε hε
    have h1 := scalar_times hw hi
    rw [← sub_zero (∫ y, (‖y-z‖^d)⁻¹ • g y ∂D.surfaceMeasure),← hp p,
      ← integral_sub h1 (hs p),← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_ae (h1.sub (hs p)).norm (hi.norm.const_mul _)
    filter_upwards [D.ae_mem_boundary] with y hy
    have he := hp' (‖y-z‖^2) ⟨hmin hy,hmax hy⟩
    unfold q at he
    rw [Real.sqrt_sq (norm_nonneg _),abs_sub_comm] at he
    simp only [Pi.sub_apply,← sub_smul,norm_smul,Real.norm_eq_abs]
    exact mul_le_mul_of_nonneg_right he.le (norm_nonneg _)
  have hl : Tendsto (fun ε : ℝ => ε * ∫ y, ‖g y‖ ∂D.surfaceMeasure) (𝓝[>] 0) (𝓝 0) := by
    have he : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
    simpa using he.mul_const (∫ y, ‖g y‖ ∂D.surfaceMeasure)
  exact norm_le_zero_iff.mp (ge_of_tendsto hl (eventually_of_mem self_mem_nhdsWithin hlim))

lemma WeightMoments.radial {D : SmoothDomain d} {B : V → Ops d} (h : WeightMoments D B)
    (hd : 0 < d) {z : V} (hz : z ∉ D.boundary) (v : V) :
    (∫ y, (‖y-z‖^d)⁻¹ • bracket v (B y) (y-z) ∂D.surfaceMeasure) = 0 :=
  radial_approx D hd hz (bracket_integrable h v (continuous_id.sub continuous_const))
    (h.radius_power v z)

end Para
end Szego.Geometry
