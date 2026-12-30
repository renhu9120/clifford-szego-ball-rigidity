import SzegoDomain.ExteriorTesting

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma shift_cauchy (D : SmoothDomain d) (t : ℝ) (x y : V) :
    coords d (shiftVector D t x y) = -cauchy (coords d) d (offset D t x) y := by
  rw [shiftVector,qdist,map_smul,one_div,cauchy_swap,neg_neg,cauchy]

lemma energy_swap (D : SmoothDomain d) (h : OperatorWall D) (t : ℝ) :
    offsetEnergy D h t =ᶠ[ae (doubleWall D)] fun p =>
      -(offsetPairing D t h (normalAction D h) p +
        offsetPairing D t (normalAction D h) h p.swap) := by
  filter_upwards [Measure.quasiMeasurePreserving_snd.ae (normal_ae D h)] with p hy
  have hneg (u v : Ops d) : -u * v = -(u*v) := by ext x i; rfl
  unfold offsetEnergy offPair offOther offsetPairing
  simp only [Prod.fst_swap,Prod.snd_swap,hy,shift_cauchy,hneg,map_neg,inner_neg_right,
    mul_assoc,neg_add]

theorem double_annihilator (D : SmoothDomain d) (hd : 2 ≤ d) (h : OperatorWall D)
    (h1 : szegoProjection D h = 0) (h2 : szegoProjection D (normalAction D h) = 0) : h = 0 := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hR := s.pos
  have hc : 0 ≤ comparisonFactor d r := by unfold comparisonFactor operatorFactor errorFactor;positivity
  suffices he : toHilbert D h = 0 by
    exact (hilbert_left D h).symm.trans ((congrArg (fromHilbert D) he).trans (map_zero _))
  refine comparison_zero D hd hc (toHilbert D h) ?_
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t hp ht
  have hp' : 0 < t := hp
  have ht' : t < r := ht
  have hi := offsetPairing_int s hp' ht' h (normalAction D h)
  have hj := offsetPairing_int s hp' ht' (normalAction D h) h
  refine ⟨offsetEnergy D h t,(hi.add hj.swap).neg.congr (energy_swap D h t).symm,?_,
    offset_comparison s hp' ht' h⟩
  have hs : Integrable (fun p : V × V => offsetPairing D t (normalAction D h) h p.swap)
      (doubleWall D) := hj.swap
  rw [integral_congr_ae (energy_swap D h t),integral_neg,integral_add hi hs]
  have hswap := integral_prod_swap (μ := D.surfaceMeasure) (ν := D.surfaceMeasure)
    (offsetPairing D t (normalAction D h) h)
  rw [hswap,offsetPairing_zero s (by omega) hp' ht' _ _ h2,
    offsetPairing_zero s (by omega) hp' ht' _ _ h1,add_zero,neg_zero]

theorem orthogonal_sum (D : SmoothDomain d) (hd : 2 ≤ d) (f : OperatorWall D) :
    szegoProjection D f + normalAction D (szegoProjection D (normalAction D f)) = f := by
  apply sub_eq_zero.mp
  apply double_annihilator D hd
  · rw [map_sub,map_add,szego_fixed D (szego_mem D f),
      project_normal_zero D (szego_mem D _),add_zero,sub_self]
  · rw [map_sub,map_add,normal_twice,map_sub,map_add,project_normal_zero D (szego_mem D f),
      szego_fixed D (szego_mem D _),zero_add,sub_self]

theorem orthogonal_complement (D : SmoothDomain d) (hd : 2 ≤ d) (f : OperatorWall D) :
    szegoProjection D f = 0 ↔ normalAction D f ∈ traceSpace D (coords d) := by
  constructor
  · intro h
    have e := congrArg (normalAction D) (orthogonal_sum D hd f)
    rw [h,zero_add,normal_twice] at e
    exact e ▸ szego_mem D (normalAction D f)
  · intro h
    have e := project_normal_zero D h
    rwa [normal_twice] at e

end Szego.Geometry
