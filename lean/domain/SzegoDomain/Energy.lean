import SzegoDomain.Sublevels

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma continuous_cross (D : SmoothDomain d) (δ : ℝ) {f : V → ℝ}
    (hc : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x) :
    ContinuousOn (crossTerm (fderiv ℝ f) (barrierForm D δ)) (closure D.inner) := by
  have h : ContinuousOn (fderiv ℝ f) (closure D.inner) :=
    fun _ hx => ((hc _ hx).continuousAt_fderiv (by simp)).continuousWithinAt
  unfold crossTerm
  exact continuousOn_finsetSum _ fun i _ => (h.clm_apply continuousOn_const).mul
    ((form_smooth D δ).continuous.continuousOn.clm_apply continuousOn_const)

lemma subharmonic_estimate (D : SmoothDomain d) (δ : ℝ) {f : V → ℝ}
    (hc : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 f x)
    (hf : ∀ x ∈ D.inner, ContDiffAt ℝ 2 f x)
    (hs : ∀ x ∈ D.inner, 0 ≤ lap (axes d) f x) :
    (∫ x in D.inner, f x * ballDiv (barrierForm D δ) x) ≤
      ∫ y, f y * barrierForm D δ y (D.normal y) ∂D.surfaceMeasure := by
  let G := barrierForm D δ
  let J := fun y => f y • G y
  have hJ (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 J x :=
    (hc x hx).smul (form_smooth D δ).contDiffAt
  have hdiv : Continuous (ballDiv G) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div (form_smooth D δ).contDiffAt
  have hi : IntegrableOn (fun x => f x * ballDiv G x) D.inner :=
    inner_integrable_cont D (fun x hx =>
      ((hc x hx).continuousAt.mul hdiv.continuousAt).continuousWithinAt)
  have hi' := inner_integrable_cont D (continuous_cross D δ hc)
  have e : EqOn (ballDiv J) (fun x => f x * ballDiv G x + crossTerm (fderiv ℝ f) G x)
      D.inner := fun x hx => div_scaled ((hc x (subset_closure hx)).differentiableAt (by simp))
        ((form_smooth D δ).differentiable (by simp) x)
  have h := domain_divergence D hJ
  rw [setIntegral_congr_fun D.isOpen_inner.measurableSet e,integral_add hi hi'] at h
  exact (le_add_of_nonneg_right (cross_positive D δ hc hf hs)).trans (le_of_eq h)

def wallSlope (D : SmoothDomain d) (δ : ℝ) (y : V) := barrierForm D δ y (D.normal y)

lemma slope_cont (D : SmoothDomain d) (δ : ℝ) : ContinuousOn (wallSlope D δ) D.boundary :=
  (form_smooth D δ).continuous.continuousOn.clm_apply
    (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)

theorem harmonic_estimate (D : SmoothDomain d) (δ C : ℝ)
    (hb : ∀ y ∈ D.boundary, ‖wallSlope D δ y‖ ≤ C)
    {v : V → ℝ} (hc : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 v x)
    (hf : ∀ x ∈ D.inner, ContDiffAt ℝ 2 v x)
    (hs : ∀ x ∈ D.inner, lap (axes d) v x = 0)
    {u : WallLp D ℝ} (he : (u : V → ℝ) =ᶠ[ae D.surfaceMeasure] v) :
    (∫ x in D.inner, min (v x^2 * ballDiv (barrierForm D δ) x) 1) ≤ C * ‖u‖^2 := by
  have hz : ∀ x ∈ D.inner, 0 ≤ lap (axes d) (fun y => v y * v y) x := by
    intro x hx
    rw [lap_mul (hf x hx) (hf x hx),hs x hx,zero_mul,mul_zero,add_zero,zero_add,smul_eq_mul]
    exact mul_nonneg (by norm_num) (Finset.sum_nonneg fun _ _ => mul_self_nonneg _)
  have hg := subharmonic_estimate D δ (f := fun y => v y * v y)
    (fun x hx => (hc x hx).mul (hc x hx)) (fun x hx => (hf x hx).mul (hf x hx)) hz
  have hd : Continuous (ballDiv (barrierForm D δ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div (form_smooth D δ).contDiffAt
  have hv : ContinuousOn v (closure D.inner) := fun _ hx => (hc _ hx).continuousAt.continuousWithinAt
  have hw : ContinuousOn v D.boundary := by rw [← D.frontier_inner];exact hv.mono frontier_subset_closure
  have hm : ContinuousOn (fun x => v x * v x * ballDiv (barrierForm D δ) x) (closure D.inner) :=
    (hv.mul hv).mul hd.continuousOn
  have hmin : ContinuousOn (fun x => min (v x * v x * ballDiv (barrierForm D δ) x) 1) (closure D.inner) := by
    fun_prop
  simp only [sq]
  refine (setIntegral_mono_on (inner_integrable_cont D hmin)
    (inner_integrable_cont D hm) D.isOpen_inner.measurableSet (fun _ _ => min_le_left _ _)).trans
    (hg.trans ?_)
  rw [← sq,← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  have hu : Integrable (fun y => ⟪u y,u y⟫) D.surfaceMeasure := by
    simpa [sq] using (Lp.memLp u).integrable_sq
  have hw' : Integrable (fun y => v y * v y * wallSlope D δ y) D.surfaceMeasure :=
    D.integrable_of_continuousOn ((hw.mul hw).mul (slope_cont D δ))
  apply integral_mono_ae hw' (hu.const_mul _)
  filter_upwards [D.ae_mem_boundary,he] with y hy he'
  rw [he',real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs,sq,mul_comm C]
  exact mul_le_mul_of_nonneg_left ((le_abs_self _).trans (hb y hy)) (mul_self_nonneg _)

end Szego.Geometry
