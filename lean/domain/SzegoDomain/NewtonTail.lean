import SzegoDomain.KSEquation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def tail (m : ℕ) (x y : V) := max (newton x y d - m) 0

lemma tail_nn (m : ℕ) (x y : V) : 0 ≤ tail m x y := le_max_right _ _

lemma tail_le (m : ℕ) (x y : V) : tail m x y ≤ newton x y d :=
  max_le (sub_le_self _ (Nat.cast_nonneg _)) (by unfold newton; positivity)

lemma tail_symm (m : ℕ) (x y : V) : tail m x y = tail m y x := by
  rw [tail,tail,newton,newton,norm_sub_rev]

lemma tail_cont (D : SmoothDomain d) (hd : 2 ≤ d) (m : ℕ) :
    (∀ x, Integrable (tail m x) D.surfaceMeasure) ∧
    Continuous (fun x => ∫ y, tail m x y ∂D.surfaceMeasure) := by
  have ha : ((d-2 : ℕ) : ℝ) < (d : ℝ) - 1 := by
    rw [Nat.cast_sub hd]
    push_cast
    linarith
  have hh : ContinuousOn (Function.uncurry (fun x y : V => newton x y d))
      {p : V × V | p.1 ≠ p.2 ∧ p.2 ∈ D.boundary} :=
    continuousOn_const.div (((continuous_fst.sub continuous_snd).norm.pow _).continuousOn)
      (fun p hp => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hp.1)))
  apply D.integrable_and_continuous_integral_of_weaklySingular hd _ (C := 1) (by positivity) ha
  · intro x y _ _ _
    rw [Real.norm_of_nonneg (tail_nn _ _ _),one_mul,Real.rpow_neg (norm_nonneg _),
      Real.rpow_natCast,← one_div]
    exact tail_le m x y
  · exact (hh.sub continuousOn_const).sup continuousOn_const

lemma small_tail (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (he : 0 < ε) :
    ∃ m : ℕ, ∀ x ∈ D.boundary, (∫ y, tail m x y ∂D.surfaceMeasure) ≤ ε := by
  let U := fun m : ℕ => {x : V | (∫ y, tail m x y ∂D.surfaceMeasure) < ε}
  have ho (m) : IsOpen (U m) := isOpen_lt (tail_cont D hd m).2 continuous_const
  have hs : D.boundary ⊆ ⋃ m, U m := by
    intro x hx
    have hi := (smooth_surface D hd).weak_singular x (by rwa [D.frontier_inner])
    have ht : Tendsto (fun m => ∫ y, tail m x y ∂D.surfaceMeasure) atTop (𝓝 0) := by
      conv_rhs => rw [← integral_zero (μ := D.surfaceMeasure) (G := ℝ)]
      refine tendsto_integral_of_dominated_convergence _ (fun m =>
        ((tail_cont D hd m).1 x).aestronglyMeasurable) hi ?_ ?_
      · intro m
        filter_upwards with y
        rw [Real.norm_of_nonneg (tail_nn _ _ _)]
        exact tail_le m x y
      · filter_upwards with y
        apply tendsto_const_nhds.congr'
        filter_upwards [tendsto_natCast_atTop_atTop.eventually
          (eventually_ge_atTop (newton x y d))] with m hm
        exact (max_eq_right (sub_nonpos.mpr hm)).symm
    exact mem_iUnion.mpr (ht.eventually (gt_mem_nhds he)).exists
  obtain ⟨s,hcover⟩ := D.isCompact_boundary.elim_finite_subcover U ho hs
  refine ⟨s.sup id,fun x hx => ?_⟩
  obtain ⟨m,hm,hx'⟩ := mem_iUnion₂.mp (hcover hx)
  have hle : m ≤ s.sup id := Finset.le_sup (f := id) hm
  refine (integral_mono ((tail_cont D hd (s.sup id)).1 x)
    ((tail_cont D hd m).1 x) ?_).trans (le_of_lt hx')
  intro y
  unfold tail
  gcongr

lemma tail_prod_int (D : SmoothDomain d) (hd : 2 ≤ d) (m : ℕ)
    {f : V → ℝ} (hf : Integrable f D.surfaceMeasure) :
    Integrable (fun p : V × V => tail m p.1 p.2 * f p.2) (doubleWall D) := by
  have hm : Measurable (fun p : V × V => tail m p.1 p.2) := by unfold tail newton;fun_prop
  refine ((weak_product D hd hf.norm).swap).mono'
    (hm.aestronglyMeasurable.mul (hf.comp_snd D.surfaceMeasure).aestronglyMeasurable) ?_
  filter_upwards with p
  change ‖tail m p.1 p.2 * f p.2‖ ≤ newton p.2 p.1 d * ‖f p.2‖
  rw [norm_mul,Real.norm_of_nonneg (tail_nn _ _ _),tail_symm]
  exact mul_le_mul_of_nonneg_right (tail_le _ _ _) (norm_nonneg _)

end KS
end Szego.Geometry
