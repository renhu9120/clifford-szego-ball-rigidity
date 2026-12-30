import SzegoDomain.HarmonicMean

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

lemma mean_flux (hd : 0 < d) (f : V → ℝ) (c : V) {r : ℝ} (hr : 0 < r) :
    sphereFlux (fun y => meanForm f c r (c+y)) r = r^d * sphereSum f c r := by
  unfold sphereFlux sphereSum
  rw [← integral_const_mul]
  apply integral_congr_ae
  filter_upwards with w
  have hz : distanceWeight c r (c + r • (w : V)) = 0 := by
    rw [distanceWeight,add_sub_cancel_left,norm_smul_coe_unitSphere hr.le,sub_self,mul_zero]
  simp only [meanForm,hz,zero_smul,sub_zero,distanceForm,add_sub_cancel_left,
    smul_apply,innerSL_apply_apply,smul_eq_mul,real_inner_smul_left,
    real_inner_self_eq_norm_sq,norm_coe_unitSphere,one_pow,mul_one]
  rw [mul_comm _ r,← mul_assoc,← pow_succ,Nat.sub_add_cancel hd]

theorem harmonic_volume (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    {r : ℝ} (hr : 0 < r) (hlt : r < R) (hs : closedBall c R ⊆ U) :
    d * (∫ y in ball c r, f y) = r^d * (sphereArea d * f c) := by
  have hh : ContDiffOn ℝ 1 (meanForm f c r) U :=
    fun x hx => (mean_reg c r (hf x hx).1).contDiffWithinAt
  have ht := (closedBall_subset_closedBall hlt.le).trans hs
  have he := integral_ball_ballDiv_center hd ho hh c hr ht
  have hz : EqOn (ballDiv (meanForm f c r)) (fun x => (d:ℝ)*f x) (ball c r) :=
    fun x hx => mean_div _ _ (hf x (ht (ball_subset_closedBall hx)))
  rw [setIntegral_congr_fun measurableSet_ball hz,integral_const_mul,mean_flux hd f c hr,
    harmonic_sphere hd ho hf hr hlt hs] at he
  exact he

theorem local_harnack (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    (hp : ∀ x ∈ U, 0 ≤ f x) {x y : V} {r : ℝ} (hr : 0 < r)
    (hs : closedBall x (4*r) ⊆ U) (hy : dist y x ≤ r) :
    f x ≤ 2^d * f y := by
  have ht : closedBall y (3*r) ⊆ U := (closedBall_subset_closedBall' (by linarith :
    3*r + dist y x ≤ 4*r)).trans hs
  have hsub : ball x r ⊆ ball y (2*r) := ball_subset_ball' (by rw [dist_comm];linarith)
  have hsub' : closedBall y (2*r) ⊆ U := (closedBall_subset_closedBall (by linarith)).trans ht
  have hc : ContinuousOn f (closedBall y (2*r)) := fun z hz =>
    (hf z (hsub' hz)).1.continuousAt.continuousWithinAt
  have hi := (hc.integrableOn_compact (isCompact_closedBall _ _)
    (μ := volume)).mono_set ball_subset_closedBall
  have hm : (∫ z in ball x r, f z) ≤ ∫ z in ball y (2*r), f z :=
    setIntegral_mono_set hi ((ae_restrict_mem measurableSet_ball).mono fun z hz =>
      hp z (hsub' (ball_subset_closedBall hz))) (Eventually.of_forall fun _ => @hsub _)
  have he := mul_le_mul_of_nonneg_left hm (Nat.cast_nonneg d)
  rw [harmonic_volume hd ho hf hr (by linarith : r < 4*r) hs,
    harmonic_volume hd ho hf (by positivity : 0 < 2*r) (by linarith : 2*r < 3*r) ht,mul_pow] at he
  have hσ := sphereArea_pos hd
  apply le_of_mul_le_mul_left _ (by positivity : 0 < r^d * sphereArea d)
  linarith

end KS
end Szego.Geometry
