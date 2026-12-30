import SzegoDomain.PoissonMass

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

abbrev doubleWall (D : SmoothDomain d) := D.surfaceMeasure.prod D.surfaceMeasure

lemma ae_walls (D : SmoothDomain d) :
    ∀ᵐ p ∂doubleWall D, p ∈ D.boundary ×ˢ D.boundary :=
  (Measure.quasiMeasurePreserving_fst.ae D.ae_mem_boundary).and
    (Measure.quasiMeasurePreserving_snd.ae D.ae_mem_boundary)

lemma wall_measurable₂ {E : Type*} [NormedAddCommGroup E] (D : SmoothDomain d)
    {f : V × V → E} (hc : ContinuousOn f (D.boundary ×ˢ D.boundary)) :
    AEStronglyMeasurable f (doubleWall D) := by
  have hm := D.isCompact_boundary.measurableSet
  have he := hc.aestronglyMeasurable (μ := doubleWall D) (hm.prod hm)
  rwa [Measure.restrict_eq_self_of_ae_mem (ae_walls D)] at he

lemma newton_bound (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, ∀ x : V, x ∈ D.boundary →
      (∫ y, newton x y d ∂D.surfaceMeasure) ≤ C := by
  have ha : ((d-2 : ℕ) : ℝ) < (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    linarith
  have hh : ContinuousOn (Function.uncurry (fun x y : V => newton x y d))
      {p : V × V | p.1 ≠ p.2 ∧ p.2 ∈ D.boundary} :=
    continuousOn_const.div (((continuous_fst.sub continuous_snd).norm.pow _).continuousOn)
      (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.1)))
  have h := D.integrable_and_continuous_integral_of_weaklySingular hd hh
    (C := 1) (by positivity) ha (by
      intro x y _ hn _
      rw [newton,Real.norm_of_nonneg (by positivity),Real.rpow_neg (norm_nonneg _),
        Real.rpow_natCast,one_mul,one_div])
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn h.2.continuousOn
  exact ⟨C,fun x hx => (le_abs_self _).trans (hC x hx)⟩

lemma weak_product (D : SmoothDomain d) (hd : 2 ≤ d) {f : V → ℝ}
    (hf : Integrable f D.surfaceMeasure) :
    Integrable (fun p : V × V => newton p.1 p.2 d * f p.1) (doubleWall D) := by
  obtain ⟨C,hC⟩ := newton_bound D hd
  have hme : Measurable (fun p : V × V => newton p.1 p.2 d) := by unfold newton;fun_prop
  have hs := smooth_surface D hd
  have hi (x : V) (hx : x ∈ D.boundary) : Integrable (fun y => newton x y d) D.surfaceMeasure :=
    hs.weak_singular x (by rwa [D.frontier_inner])
  have hm : AEStronglyMeasurable (fun p : V × V => newton p.1 p.2 d * f p.1) (doubleWall D) :=
    hme.aestronglyMeasurable.mul (hf.comp_fst D.surfaceMeasure).aestronglyMeasurable
  apply (integrable_prod_iff hm).mpr
  constructor
  · filter_upwards [D.ae_mem_boundary] with x hx
    exact (hi x hx).mul_const (f x)
  · refine (hf.norm.const_mul C).mono' ?_ ?_
    · exact hm.norm.integral_prod_right'
    filter_upwards [D.ae_mem_boundary] with x hx
    have e (y) : ‖newton x y d * f x‖ = newton x y d * ‖f x‖ := by
      rw [norm_mul,Real.norm_of_nonneg (by unfold newton;positivity : 0 ≤ newton x y d)]
    simp only [e]
    rw [integral_mul_const,Real.norm_of_nonneg (mul_nonneg (integral_nonneg
      (fun y => by unfold newton;positivity)) (norm_nonneg _))]
    exact mul_le_mul_of_nonneg_right (hC x hx) (norm_nonneg _)

def pWeight (t : ℝ) (f : V → ℝ) (p : V × V) := approxKernel t p.1 p.2 * f p.1
def pError (t : ℝ) (f : V → ℝ) (p : V × V) :=
  (approxKernel t p.1 p.2 * ‖p.1-p.2‖) * f p.1

lemma pWeight_int (D : SmoothDomain d) {t : ℝ} (ht : 0 < t) {f : V → ℝ}
    (hf : Integrable f D.surfaceMeasure) : Integrable (pWeight t f) (doubleWall D) :=
  (hf.comp_fst D.surfaceMeasure).bdd_mul (approx_cont ht).aestronglyMeasurable
    (c := t/t^d) (Eventually.of_forall fun p => by
      rw [Real.norm_of_nonneg (approx_nn ht _ _)]
      exact approx_bound ht _ _)


lemma pError_int (D : SmoothDomain d) {t : ℝ} (ht : 0 < t) {f : V → ℝ}
    (hf : Integrable f D.surfaceMeasure) : Integrable (pError t f) (doubleWall D) := by
  have he : Continuous (fun p : V × V => ‖p.1-p.2‖) := by fun_prop
  obtain ⟨C,hC⟩ := (D.isCompact_boundary.prod D.isCompact_boundary).exists_bound_of_continuousOn
    he.continuousOn
  refine ((pWeight_int D ht hf).bdd_mul he.aestronglyMeasurable
    ((ae_walls D).mono fun p hp => hC p hp)).congr (Eventually.of_forall fun p => ?_)
  simp only [pWeight,pError]
  ring

lemma pError_limit (D : SmoothDomain d) (hd : 2 ≤ d) {f : V → ℝ}
    (hf : Integrable f D.surfaceMeasure) :
    Tendsto (fun t => ∫ p, pError t f p ∂doubleWall D) (𝓝[>] (0:ℝ)) (𝓝 0) := by
  have hi := weak_product D hd hf.norm
  conv_rhs => rw [← integral_zero (μ := doubleWall D) (G := ℝ)]
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hi ?_
  · filter_upwards [self_mem_nhdsWithin] with t ht
    exact (pError_int D ht hf).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin] with t hp
    have ht : 0 < t := hp
    filter_upwards with p
    rw [pError,norm_mul,Real.norm_of_nonneg (mul_nonneg (approx_nn ht _ _) (norm_nonneg _))]
    refine mul_le_mul_of_nonneg_right ?_ (norm_nonneg _)
    unfold approxKernel newton
    have hpos := norm_nonneg (p.1-p.2)
    generalize ‖p.1 - p.2‖ = r at *
    by_cases hr : r = 0
    · simp [hr]
    have hr' : 0 < r := by positivity
    have hx : (t+r)^d = (t+r)^(d-2)*(t+r)^2 := by rw [←pow_add,Nat.sub_add_cancel hd]
    rw [div_mul_eq_mul_div,div_le_div_iff₀ (by positivity) (by positivity),hx,one_mul]
    calc
      _ ≤ (t+r)^2*(t+r)^(d-2) :=
        mul_le_mul (by nlinarith) (pow_le_pow_left₀ hr'.le (by linarith) _)
          (by positivity) (by positivity)
      _ = _ := mul_comm _ _
  · filter_upwards with p
    by_cases he : p.1 = p.2
    · simp [pError,he]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have hc : ContinuousAt (fun t : ℝ => pError t f p) 0 := by
      unfold pError approxKernel
      fun_prop (disch := first | positivity | simp [hp.ne'])
    simpa [pError,approxKernel] using hc.continuousWithinAt (s := Ioi 0) |>.tendsto

lemma pWeight_bounds (D : SmoothDomain d) {t c C : ℝ} (ht : 0 < t)
    (hlo : ∀ x ∈ D.boundary, c ≤ ∫ y, approxKernel t x y ∂D.surfaceMeasure)
    (hhi : ∀ x : V, (∫ y, approxKernel t x y ∂D.surfaceMeasure) ≤ C)
    {f : V → ℝ} (hf : Integrable f D.surfaceMeasure) (hn : ∀ x, 0 ≤ f x) :
    c * (∫ x, f x ∂D.surfaceMeasure) ≤ (∫ p, pWeight t f p ∂doubleWall D) ∧
    (∫ p, pWeight t f p ∂doubleWall D) ≤ C * (∫ x, f x ∂D.surfaceMeasure) := by
  have hi := pWeight_int D ht hf
  rw [integral_prod _ hi,← integral_const_mul,← integral_const_mul]
  constructor
  · apply integral_mono_ae (hf.const_mul _) hi.integral_prod_left
    filter_upwards [D.ae_mem_boundary] with x hx
    simp only [pWeight,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hlo x hx) (hn _)
  · apply integral_mono_ae hi.integral_prod_left (hf.const_mul _)
    filter_upwards with x
    simp only [pWeight,integral_mul_const]
    exact mul_le_mul_of_nonneg_right (hhi x) (hn _)

end Szego.Geometry
