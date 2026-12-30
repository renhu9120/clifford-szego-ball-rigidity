import SzegoDomain.ConeComparison

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma raw_integrable (D : SmoothDomain d) (h : OperatorWall D) {x : V} (hx : x ∉ D.boundary) :
    Integrable (fun y => (cauchy (coords d) d x y * normalMatrix D y) * h y)
      D.surfaceMeasure := by
  have hc : ContinuousOn (cauchy (coords d) d x) D.boundary := fun y hy =>
    (cauchy_smooth _ (show y ≠ x from fun e => hx (e ▸ hy))).continuousAt.continuousWithinAt
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)
  exact (wall_l2 D (hc.mul hn)).integrable_mul (Lp.memLp h)

lemma cone_layer (hd : 0 < d) {r t A : ℝ} (s : Rolling D.inner D.normal r) (ht : 0 < t)
    (hr : t < r) (ha : 1 ≤ A) {x p : V} (hp : p ∈ D.boundary) (hi : x ∈ D.inner)
    (hx : ‖x-p‖ ≤ A*t) (hm : ∀ y ∈ D.boundary, t ≤ ‖x-y‖)
    (h : traceSpace D (coords d)) :
    sphereArea d * ‖hardyField D (coords d) h x‖ ≤
      coneFactor d A * (∫ y, approxKernel t p y * ‖h.val y‖ ∂D.surfaceMeasure) := by
  let z := offset D t p
  have hz : z ∉ closure D.inner := offset_outside s ht hr hp
  have h0 : rawCauchy D h.val z = 0 := raw_outside D hd (h := h) EventuallyEq.rfl hz
  have h1 : rawCauchy D h.val x = sphereArea d • hardyField D (coords d) h x :=
    raw_inside D hd EventuallyEq.rfl x
  have h2 := raw_integrable D h.val (show x ∉ D.boundary from (show D.ρ x < 0 from hi).ne)
  have h3 := raw_integrable D h.val (show z ∉ D.boundary from fun he => hz (wall_closure D he))
  have h4 := (poissonKernel d t ht).row_int ((Lp.memLp h.val).integrable (by norm_num)).norm p
  rw [← Real.norm_of_nonneg (sphereArea_pos hd).le,← norm_smul,← h1,← sub_zero (rawCauchy _ _ x),← h0,
    rawCauchy,rawCauchy,← integral_sub h2 h3,← integral_const_mul]
  apply norm_integral_le_of_norm_le (h4.const_mul _)
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [← sub_mul,← sub_mul,← mul_assoc]
  exact (norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_right (cone_comparison s ht hr ha hp hy hx (hm _ hy)) (norm_nonneg _))

theorem cone_maximal (D : SmoothDomain d) (hd : 0 < d) {a : ℝ} (ha : 1 < a) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ h : traceSpace D (coords d),
      ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧ (∀ y, 0 ≤ g y) ∧
        (∫ y, g y^2 ∂D.surfaceMeasure) ≤ C*(∫ y, ‖h.val y‖^2 ∂D.surfaceMeasure) ∧
        ∀ᵐ p ∂D.surfaceMeasure, ∀ x, InCone D a p x → ‖hardyField D (coords d) h x‖ ≤ g p := by
  obtain ⟨r,s⟩ := smooth_rolling D
  obtain ⟨A,hA,h⟩ := cone_scale D s.pos ha
  obtain ⟨B,hB,hb⟩ := poisson_maximal D hd
  have hσ := sphereArea_pos hd
  have hA' : 0 < A := by linarith
  let T := 2*coneFactor d A / sphereArea d
  have ht : 0 ≤ coneFactor d A := by unfold coneFactor;positivity
  have hT : 0 ≤ T := by unfold T;positivity
  refine ⟨T^2*B,by positivity,fun u => ?_⟩
  obtain ⟨g,hg,h0,h1,h2⟩ := hb _ (Lp.memLp u.val).norm (fun _ => norm_nonneg _)
  refine ⟨fun y => T*g y,hg.const_mul _,fun y => mul_nonneg hT (h0 y),?_,?_⟩
  · simp_rw [mul_pow]
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left h1 (sq_nonneg _)
  · filter_upwards [D.ae_mem_boundary,h2] with p hp h3
    intro x hx
    obtain ⟨t,hp',hr,h4,h5,h6⟩ := h p hp x hx
    have h7 := (cone_layer hd s hp' hr hA hp hx.1 h5 h6 u).trans
      (mul_le_mul_of_nonneg_left (h3 _ hp' h4) ht)
    unfold T
    rw [div_mul_eq_mul_div,le_div_iff₀' hσ]
    linarith

end Szego.Geometry.NT
