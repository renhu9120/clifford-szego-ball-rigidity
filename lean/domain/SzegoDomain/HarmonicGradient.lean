import SzegoDomain.SingularReproduction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {U : Set (Space d)} {f : Space d → ℝ} {c : Space d} {R : ℝ}

lemma translated_mean (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    (hr : 0 < R) (hs : closedBall c (4*R) ⊆ U) (hp : ∀ y ∈ closedBall c (4*R), 0 ≤ f y)
    {t : ℝ} (ht : 0 < t) (ht' : t < R) {v : V} (hv : ‖v‖ = 1) :
    R^d * f (c+t • v) ≤ (R+t)^d * f c := by
  have he : dist (c+t • v) c = t := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,hv,mul_one,Real.norm_of_nonneg ht.le]
  have hsub : ball (c+t • v) R ⊆ ball c (R+t) := ball_subset_ball' (by rw [he])
  have hh : closedBall (c+t • v) (2*R) ⊆ U :=
    (closedBall_subset_closedBall' (by linarith : 2*R + dist (c+t • v) c ≤ 4*R)).trans hs
  have hs' : closedBall c (R+t) ⊆ closedBall c (4*R) := closedBall_subset_closedBall (by linarith)
  have hc : ContinuousOn f (closedBall c (R+t)) := fun z hz =>
    (hf z (hs (hs' hz))).1.continuousAt.continuousWithinAt
  have hi := (hc.integrableOn_compact (isCompact_closedBall _ _)
    (μ := volume)).mono_set ball_subset_closedBall
  have hm : (∫ z in ball (c+t • v) R, f z) ≤ ∫ z in ball c (R+t), f z :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono fun z hz =>
      hp z (hs' (ball_subset_closedBall hz))) (Eventually.of_forall fun _ => @hsub _)
  have h := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)
  rw [harmonic_volume hd ho hf hr (by linarith : R < 2*R) hh,
    harmonic_volume hd ho hf (by positivity : 0 < R+t) (by linarith : R+t < 4*R) hs] at h
  apply le_of_mul_le_mul_left _ (sphereArea_pos hd)
  linarith

lemma harmonic_one_sided (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    (hr : 0 < R) (hs : closedBall c (4*R) ⊆ U) (hp : ∀ y ∈ closedBall c (4*R), 0 ≤ f y)
    {v : V} (hv : ‖v‖ = 1) : R * pd v f c ≤ d * f c := by
  have hc := (hf c (hs (mem_closedBall_self (by positivity)))).1.differentiableAt (by norm_num)
  have he : HasDerivAt (fun t : ℝ => c+t • v) v 0 := by
    simpa only [one_smul] using (((hasDerivAt_id' (0:ℝ)).smul_const v).const_add c)
  have hi : HasFDerivAt f (fderiv ℝ f c) (c+(0:ℝ) • v) := by simpa using hc.hasFDerivAt
  have h1 : HasDerivAt (fun t : ℝ => R^d*f (c+t • v)) (R^d*pd v f c) 0 :=
    (hi.comp_hasDerivAt (f := fun t : ℝ => c+t • v) 0 he).const_mul _
  have h2 : HasDerivAt (fun t : ℝ => (R+t)^d*f c) (d*R^(d-1)*f c) 0 := by
    simpa using ((((hasDerivAt_id' (0:ℝ)).const_add R).pow d).mul_const (f c))
  have ht : R^d * pd v f c ≤ d*R^(d-1)*f c := by
    apply le_of_tendsto_of_tendsto h1.tendsto_slope_zero_right h2.tendsto_slope_zero_right
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t h h'
    have h0 : 0 < t := h
    simp only [zero_add,zero_smul,add_zero,smul_eq_mul]
    exact mul_le_mul_of_nonneg_left (sub_le_sub (translated_mean hd ho hf hr hs hp h0 h' hv) le_rfl) (by positivity)
  apply le_of_mul_le_mul_left _ (pow_pos hr (d-1))
  rw [← mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
  linarith

theorem harmonic_gradient (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    (hr : 0 < R) (hs : closedBall c (4*R) ⊆ U) {M : ℝ}
    (hm : ∀ y ∈ closedBall c (4*R), |f y| ≤ M)
    {v : V} (hv : ‖v‖ = 1) : R * |pd v f c| ≤ 2*d*M := by
  let H := fun z => M - f z
  have hh (y) (hy : y ∈ U) : solvesLaplace H y := harmonic_difference (hf y hy) M
  have hp (y) (hy : y ∈ closedBall c (4*R)) : 0 ≤ H y := sub_nonneg.mpr (le_trans
    (le_abs_self _) (hm y hy))
  have hc := mem_closedBall_self (x := c) (by positivity : 0 ≤ 4*R)
  have h := (hf c (hs hc)).1.differentiableAt (by norm_num)
  have h1 := harmonic_one_sided hd ho hh hr hs hp hv
  have h2 := harmonic_one_sided hd ho hh hr hs hp (v := -v) (by rw [norm_neg,hv])
  have he (w : V) : pd w H c = -pd w f c := by
    unfold H pd
    rw [((hasFDerivAt_const M c).fun_sub h.hasFDerivAt).fderiv,sub_apply,zero_apply,zero_sub]
  rw [he] at h1 h2
  rw [show pd (-v) f c = -pd v f c from map_neg _ _,neg_neg] at h2
  have hu : (d:ℝ)*H c ≤ 2*d*M := by
    unfold H
    nlinarith [(abs_le.mp (hm c hc)).1, Nat.cast_nonneg (α := ℝ) d]
  rw [← abs_of_pos hr,← abs_mul,abs_le]
  constructor <;> linarith

end KS
end Szego.Geometry
