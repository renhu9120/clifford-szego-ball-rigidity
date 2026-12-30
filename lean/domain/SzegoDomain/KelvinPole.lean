import SzegoDomain.EvenRepresentation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def reflectedPole (o a : V) (R : ℝ) := o + (R^2 / ‖a-o‖^2) • (a-o)

lemma reflected_outside {o a : V} {R : ℝ} (hr : 0 < R) (ha : a ∈ ball o R) (hn : a ≠ o) :
    reflectedPole o a R ∉ closure (ball o R) := by
  rw [closure_ball o hr.ne',mem_closedBall,dist_eq_norm,reflectedPole,add_sub_cancel_left,norm_smul,
    Real.norm_of_nonneg (by positivity)]
  rw [mem_ball,dist_eq_norm] at ha
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  apply not_le.mpr
  field_simp
  exact ha

lemma reflected_distance {o a y : V} {R : ℝ} (hr : 0 < R) (hn : a ≠ o) (hy : ‖y-o‖ = R) :
    ‖y-reflectedPole o a R‖ = R / ‖a-o‖ * ‖y-a‖ := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  apply (sq_eq_sq₀ (norm_nonneg _) (by positivity)).mp
  rw [reflectedPole,← sub_sub, norm_sub_sq_real, real_inner_smul_right,norm_smul,
    Real.norm_of_nonneg (by positivity),mul_pow (R / ‖a-o‖),
    show y-a = (y-o)-(a-o) by abel,norm_sub_sq_real (y-o),hy]
  field_simp
  ring

lemma reflected_product {o a y : V} {R : ℝ} (hn : a ≠ o) (hy : ‖y-o‖ = R) :
    coords d (y-reflectedPole o a R) * coords d (a-o) =
      -(coords d (y-o) * coords d (y-a)) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [reflectedPole,← sub_sub,map_sub,map_smul,sub_mul,smul_mul_assoc,cliff_sq (axes_frame d),
    smul_smul,div_mul_cancel₀ _ (by positivity : ‖a-o‖^2 ≠ 0),
    show y-a = (y-o)-(a-o) by abel,map_sub (coords d) (y-o) (a-o),mul_sub,cliff_sq (axes_frame d),hy,neg_sub]

lemma rigid_centres {o a : V} {R r : ℝ} (hR : 0 < R) (hr : 0 < r)
    (he : ball o R = ball a r) : a = o := by
  by_contra hn
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  have aux (u v : V) (s t : ℝ) (hs : 0 < s) (ht : 0 < t) (hv : 0 < ‖v-u‖)
      (e : ball u s = ball v t) : s < t := by
    let y := u - (s/‖v-u‖) • (v-u)
    have h : y ∈ frontier (ball u s) := by
      rw [frontier_ball u hs.ne',mem_sphere,dist_eq_norm,
        show y-u = -((s/‖v-u‖) • (v-u)) by unfold y;abel,norm_neg,norm_smul,
        Real.norm_of_nonneg (by positivity),div_mul_cancel₀ _ hv.ne']
    rw [e,frontier_ball v ht.ne',mem_sphere,dist_eq_norm] at h
    have h' : y-v = -((s/‖v-u‖+1) • (v-u)) := by
      unfold y; rw [add_smul,one_smul];abel
    rw [h',norm_neg,norm_smul,Real.norm_of_nonneg (by positivity),add_mul,one_mul,
      div_mul_cancel₀ _ hv.ne'] at h
    linarith
  have hp' : 0 < ‖o-a‖ := by rwa [norm_sub_rev]
  exact (aux o a R r hR hr hp he).asymm (aux a o r R hr hR hp' he.symm)

end Szego.Geometry
