import SzegoDomain.SphereAverage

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

theorem harmonic_sphere (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    {r : ℝ} (hr : 0 < r) (hlt : r < R) (hs : closedBall c R ⊆ U) :
    sphereSum f c r = sphereArea d * f c := by
  have he (t) (ht : t ∈ Icc (0:ℝ) r) : HasDerivAt (sphereSum f c) (sphereDiff f c t) t :=
    sphere_diff ((abs_of_nonneg ht.1).trans_lt (ht.2.trans_lt hlt)) fun x hx => (hf x (hs hx)).1
  have hs' : EqOn (sphereSum f c) (fun _ => sphereSum f c r) (Ioc 0 r) := by
    intro y hy
    have hm (t) (ht : t ∈ Ioc (0:ℝ) r) :
        HasDerivWithinAt (sphereSum f c) 0 (Ioc 0 r) t := by
      have h := he t ⟨ht.1.le,ht.2⟩
      rw [sphere_diff_zero hd ho hf ht.1 ((closedBall_subset_closedBall
        (ht.2.trans hlt.le)).trans hs)] at h
      exact h.hasDerivWithinAt
    have h := (convex_Ioc (0:ℝ) r).norm_image_sub_le_of_norm_hasDerivWithin_le
      hm (C := 0) (fun _ _ => (norm_zero).le) (right_mem_Ioc.mpr hr) hy
    rw [zero_mul,norm_le_zero_iff,sub_eq_zero] at h
    exact h
  have he' := hs'.of_subset_closure
    (show ContinuousOn (sphereSum f c) (Icc 0 r) from fun t ht =>
      (he t ht).continuousAt.continuousWithinAt)
    continuousOn_const Ioc_subset_Icc_self (by rw [closure_Ioc hr.ne])
  have h0 : sphereSum f c 0 = sphereSum f c r := he' (left_mem_Icc.mpr hr.le)
  rw [← h0,sphereSum]
  simp only [zero_smul,add_zero,integral_const,smul_eq_mul,sphereArea]

def distanceForm (c y : V) := innerSL ℝ (y-c)
def distanceWeight (c : V) (r : ℝ) (y : V) := (1/2:ℝ)*(‖y-c‖^2-r^2)

lemma distance_diff (c : V) (r : ℝ) (y : V) :
    HasFDerivAt (distanceWeight c r) (distanceForm c y) y := by
  have he := ((((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c).norm_sq).sub_const (r^2)).const_mul (1/2:ℝ)
  convert he using 1 <;> try rfl
  ext z : 1
  simp [distanceForm]

lemma distance_form_diff (c y : V) : HasFDerivAt (distanceForm c) (innerSL ℝ) y := by
  unfold distanceForm
  simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
    ((innerSL ℝ (E := V)).hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const c))

lemma distance_div (c x : V) : ballDiv (distanceForm c) x = d := by
  unfold ballDiv
  rw [(distance_form_diff c x).fderiv]
  change (∑ i : Fin d, ⟪(EuclideanSpace.single i 1 : V),EuclideanSpace.single i 1⟫) = _
  simp

def meanForm (f : V → ℝ) (c : V) (r : ℝ) (x : V) :=
  f x • distanceForm c x - distanceWeight c r x • fderiv ℝ f x

lemma mean_reg (c : V) (r : ℝ) {x : V} (hf : ContDiffAt ℝ 2 f x) :
    ContDiffAt ℝ 1 (meanForm f c r) x := by
  have hu : ContDiffAt ℝ 1 (fun y : V => y-c) x := contDiffAt_id.sub contDiffAt_const
  have hd : ContDiffAt ℝ 1 (distanceForm c) x := (innerSL ℝ).contDiff.contDiffAt.comp x hu
  have hw : ContDiffAt ℝ 1 (distanceWeight c r) x :=
    contDiffAt_const.mul ((hu.norm_sq ℝ).sub contDiffAt_const)
  exact ((hf.of_le (by norm_num)).smul hd).sub (hw.smul (hf.fderiv_right (by norm_num)))

lemma mean_div (c : V) (r : ℝ) {x : V} (hf : solvesLaplace f x) :
    ballDiv (meanForm f c r) x = d * f x := by
  have h1 := hf.1.differentiableAt (by norm_num)
  have h2 := (hf.1.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt (by simp)
  have h3 := (distance_form_diff c x).differentiableAt
  have h4 := (distance_diff c r x).differentiableAt
  have he : ballDiv (meanForm f c r) x =
      ballDiv (fun y => f y • distanceForm c y) x -
        ballDiv (fun y => distanceWeight c r y • fderiv ℝ f y) x := by
    unfold ballDiv meanForm
    rw [← Finset.sum_sub_distrib,((h1.hasFDerivAt.fun_smul h3.hasFDerivAt).fun_sub
      (h4.hasFDerivAt.fun_smul h2.hasFDerivAt)).fderiv,(h1.hasFDerivAt.fun_smul h3.hasFDerivAt).fderiv,
      (h4.hasFDerivAt.fun_smul h2.hasFDerivAt).fderiv]
    rfl
  rw [he,div_scaled h1 h3,div_scaled h4 h2,distance_div,lap_div hf.1,hf.2,mul_zero,zero_add]
  have hh : crossTerm (fderiv ℝ (distanceWeight c r)) (fderiv ℝ f) x =
      crossTerm (fderiv ℝ f) (distanceForm c) x := by
    unfold crossTerm
    rw [(distance_diff c r x).fderiv]
    exact Finset.sum_congr rfl fun _ _ => mul_comm _ _
  rw [hh,add_sub_cancel_right,mul_comm]

end KS
end Szego.Geometry
