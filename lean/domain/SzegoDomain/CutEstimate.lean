import SzegoDomain.PositiveTest

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma cut_estimate (D : SmoothDomain d) (δ C : ℝ)
    (hb : ∀ y ∈ D.boundary, ‖wallSlope D δ y‖ ≤ C)
    {v : V → ℝ} (hc : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 v x)
    (hf : ∀ x ∈ D.inner, ContDiffAt ℝ 2 v x)
    (hs : ∀ x ∈ D.inner, lap (axes d) v x = 0)
    {u : WallLp D ℝ} (he : ∀ᵐ y ∂D.surfaceMeasure, v y ≤ u y) :
    (∫ x in D.inner, min (cut (v x) * ballDiv (barrierForm D δ) x) 1) ≤
      3*|C| * ‖u‖^2 := by
  have h₁ (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 (cut ∘ v) x :=
    (cut_smooth.of_le (by norm_num : (1 : ℕ∞ω) ≤ 2)).contDiffAt.comp x (hc x hx)
  have h₂ (x) (hx : x ∈ D.inner) : ContDiffAt ℝ 2 (cut ∘ v) x :=
    cut_smooth.contDiffAt.comp x (hf x hx)
  have hg := subharmonic_estimate D δ h₁ h₂ (fun x hx => cut_subharmonic (hf x hx) (hs x hx))
  have hd : Continuous (ballDiv (barrierForm D δ)) :=
    continuous_iff_continuousAt.mpr fun _ => continuous_div (form_smooth D δ).contDiffAt
  have hv : ContinuousOn (fun x => cut (v x)) (closure D.inner) :=
    fun _ hx => (h₁ _ hx).continuousAt.continuousWithinAt
  have hw := hv.mono (wall_closure D)
  have hm : ContinuousOn (fun x => cut (v x) * ballDiv (barrierForm D δ) x) (closure D.inner) :=
    hv.mul hd.continuousOn
  have hmin : ContinuousOn (fun x => min (cut (v x) * ballDiv (barrierForm D δ) x) 1)
      (closure D.inner) := hm.inf continuousOn_const
  refine (setIntegral_mono_on (inner_integrable_cont D hmin)
    (inner_integrable_cont D hm) D.isOpen_inner.measurableSet (fun _ _ => min_le_left _ _)).trans
    (hg.trans ?_)
  rw [← real_inner_self_eq_norm_sq,L2.inner_def,← integral_const_mul]
  have hu : Integrable (fun y => ⟪u y,u y⟫) D.surfaceMeasure := by
    simpa [sq] using (Lp.memLp u).integrable_sq
  have hw' : Integrable (fun y => cut (v y) * wallSlope D δ y) D.surfaceMeasure :=
    D.integrable_of_continuousOn (hw.mul (slope_cont D δ))
  apply integral_mono_ae hw' (hu.const_mul _)
  filter_upwards [D.ae_mem_boundary,he] with y hy he'
  rw [real_inner_self_eq_norm_sq,Real.norm_eq_abs,sq_abs]
  have h3 : wallSlope D δ y ≤ |C| :=
    (le_abs_self _).trans ((hb y hy).trans (le_abs_self _))
  calc
    _ ≤ cut (v y) * |C| := mul_le_mul_of_nonneg_left h3 (cut_nn _)
    _ ≤ 3 * (u y)^2 * |C| := mul_le_mul_of_nonneg_right (cut_bound he') (abs_nonneg _)
    _ = _ := by ring

def positiveDeviation (D : SmoothDomain d) (l : Ops d →L[ℝ] ℝ)
    (b : ℝ) (h : OperatorWall D) (x : V) :=
  Real.sqrt (cut (l (cauchyExtension D (coords d) h x) - b))

lemma positive_energy (D : SmoothDomain d) (hd : 0 < d)
    (l : Ops d →L[ℝ] ℝ) (b δ C : ℝ) (hb : ∀ y ∈ D.boundary, ‖wallSlope D δ y‖ ≤ C)
    {k : OperatorWall D} (hk : ∀ᵐ y ∂D.surfaceMeasure, l (k y) ≤ b)
    (h : OperatorWall D) (hh : h ∈ regularTraces D (coords d)) :
    (∫ x in D.inner, min (positiveDeviation D l b h x ^ 2 * ballDiv (barrierForm D δ) x) 1) ≤
      3*|C| * ‖l.compLpL 2 D.surfaceMeasure (h-k)‖^2 := by
  obtain ⟨f,hf,hl,he⟩ := hh
  let v := fun y => l (f y) - b
  have hc (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 v x :=
    (l.contDiff.contDiffAt.comp x (hf x hx)).sub contDiffAt_const
  have heq := extend_trace_field D hd (axes_frame d) hf hl he
  have hv (x) (hx : x ∈ D.inner) : solvesLaplace v x := by
    let w := cauchyExtension D (coords d) h
    have hs (z) (hz : z ∈ D.inner) : ContDiffAt ℝ 2 w z :=
      (extension_regular D hd (axes_frame d) h hz).1.of_le (by simp)
    have hm := harmonic_of_left D.isOpen_inner (axes_frame d) (F := w)
      (fun y hy => (extension_regular D hd (axes_frame d) h hy).2) hx (hs x hx)
    have hh := Para.solves_map l (show solvesLaplace w x from ⟨hs x hx,hm⟩)
    have ee : (fun y => (l ∘ w) y + -b) =ᶠ[𝓝 x] v := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      simp only [w,v,Function.comp_apply,heq hy,sub_eq_add_neg]
    have h0 : ContDiffAt ℝ 2 (fun _ : V => -b) x := contDiffAt_const
    exact Para.solves_congr ee ⟨hh.1.add h0,by
      rw [lap_add_algebra hh.1 h0,hh.2];simp [lap,pd_const_zero]⟩
  have hE : ∀ᵐ y ∂D.surfaceMeasure, v y ≤ l.compLpL 2 D.surfaceMeasure (h-k) y := by
    filter_upwards [l.coeFn_compLpL (h-k),Lp.coeFn_sub h k,he,hk] with y hy hz hy' ht
    rw [hy,hz,Pi.sub_apply,map_sub,hy']
    exact sub_le_sub_left ht _
  refine le_trans (le_of_eq ?_) (cut_estimate D δ C hb hc
    (fun x hx => (hv x hx).1) (fun x hx => (hv x hx).2) hE)
  apply setIntegral_congr_fun D.isOpen_inner.measurableSet
  intro x hx
  simp only [positiveDeviation,v,heq hx,Real.sq_sqrt (cut_nn _)]

end Szego.Geometry
