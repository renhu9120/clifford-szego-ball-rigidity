import SzegoDomain.BoundedTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]

def cap (b : ℝ) (z : A) := (b / max b ‖z‖) • z

lemma cap_cont {b : ℝ} (hb : 0 < b) : Continuous (cap b : A → A) :=
  (continuous_const.div₀ (continuous_const.sup continuous_norm)
    (fun z => (hb.trans_le (le_max_left b ‖z‖)).ne')).smul continuous_id

lemma cap_estimate {b : ℝ} (hb : 0 < b) (z : A) :
    ‖cap b z‖ ≤ b ∧ ‖z-cap b z‖ = max (‖z‖-b) 0 := by
  unfold cap
  rcases le_total ‖z‖ b with h|h
  · rw [max_eq_left h,div_self hb.ne',one_smul,sub_self,norm_zero,
      max_eq_right (sub_nonpos.mpr h)]
    exact ⟨h,rfl⟩
  have hz := hb.trans_le h
  rw [max_eq_right h,norm_smul,Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hz.ne',
    max_eq_left (sub_nonneg.mpr h)]
  refine ⟨le_rfl,?_⟩
  have h1 : 0 ≤ 1 - b/‖z‖ := sub_nonneg.mpr ((div_le_one hz).mpr h)
  rw [show z - (b / ‖z‖) • z = (1 - b/‖z‖) • z by rw [sub_smul,one_smul],
    norm_smul,Real.norm_of_nonneg h1,sub_mul,one_mul,div_mul_cancel₀ _ hz.ne']

lemma integral_continuity (D : SmoothDomain d) (hd : 2 ≤ d) (F : V → V → A)
    (hm : ∀ x ∈ D.boundary, AEStronglyMeasurable (F x) D.surfaceMeasure)
    (hc : ∀ x ∈ D.boundary, ∀ᵐ y ∂D.surfaceMeasure, ContinuousWithinAt (fun z => F z y) D.boundary x)
    {C : ℝ} (hC : 0 < C)
    (hbound : ∀ x ∈ D.boundary, ∀ᵐ y ∂D.surfaceMeasure, ‖F x y‖ ≤ C*newton x y d) :
    ContinuousOn (fun x => ∫ y, F x y ∂D.surfaceMeasure) D.boundary := by
  by_cases ha : CompleteSpace A
  · have hi (x) (hx : x ∈ D.boundary) : Integrable (F x) D.surfaceMeasure :=
      (((smooth_surface D hd).weak_singular x (by rwa [D.frontier_inner])).const_mul C).mono'
        (hm x hx) (hbound x hx)
    let b := fun m : ℕ => C*((m : ℝ)+1)
    have hb (m : ℕ) : 0 < b m := by unfold b;positivity
    let G := fun m (x : V) y => cap (b m) (F x y)
    have hg (m) (x) (hx : x ∈ D.boundary) : Integrable (G m x) D.surfaceMeasure :=
      (integrable_const (b m)).mono' ((cap_cont (hb m)).comp_aestronglyMeasurable (hm _ hx))
        (Eventually.of_forall fun _ => (cap_estimate (hb m) _).1)
    have hgc (m) : ContinuousOn (fun x => ∫ y, G m x y ∂D.surfaceMeasure) D.boundary := by
      intro x hx
      refine continuousWithinAt_of_dominated (bound := fun _ => b m)
        (eventually_of_mem self_mem_nhdsWithin fun z hz => (hg m z hz).aestronglyMeasurable)
        (Eventually.of_forall fun _ => Eventually.of_forall fun _ => (cap_estimate (hb m) _).1)
        (integrable_const _) ?_
      filter_upwards [hc x hx] with y hy
      exact (cap_cont (A := A) (hb m)).continuousAt.comp_continuousWithinAt hy
    apply TendstoUniformlyOn.continuousOn (F := fun m x => ∫ y, G m x y ∂D.surfaceMeasure)
      (p := atTop) _ (Eventually.of_forall hgc).frequently
    rw [Metric.tendstoUniformlyOn_iff]
    intro ε hε
    obtain ⟨m,hsmall⟩ := small_tail D hd (show 0 < ε / (2*C) by positivity)
    filter_upwards [eventually_ge_atTop m] with k hk
    intro x hx
    rw [dist_eq_norm,← integral_sub (hi x hx) (hg k x hx)]
    refine lt_of_le_of_lt ((norm_integral_le_integral_norm _).trans ?_)
      (show C*(ε/(2*C)) < ε by field_simp;linarith)
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (hsmall x hx) hC.le)
    rw [← integral_const_mul]
    refine integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _)
      (((tail_cont D hd m).1 x).const_mul C) ?_
    filter_upwards [hbound x hx] with y hy
    rw [show G k x y = cap (b k) (F x y) from rfl,(cap_estimate (hb k) _).2]
    apply max_le _ (mul_nonneg hC.le (tail_nn _ _ _))
    have he := mul_le_mul_of_nonneg_left (le_max_left (newton x y d - m) 0) hC.le
    have hl := mul_le_mul_of_nonneg_left (show (m:ℝ) ≤ k by exact_mod_cast hk) hC.le
    unfold b tail
    linarith
  · simp [integral,ha];exact continuousOn_const

end KS
end Szego.Geometry
