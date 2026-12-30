import SzegoDomain.LogDetHarmonic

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

def sphereSum (f : V → ℝ) (c : V) (t : ℝ) :=
  ∫ w : unitSphere d, f (c + t • (w : V)) ∂sphereMeasure d

def sphereDiff (f : V → ℝ) (c : V) (t : ℝ) :=
  ∫ w : unitSphere d, fderiv ℝ f (c + t • (w : V)) w ∂sphereMeasure d

lemma radial_mem {t : ℝ} (ht : |t| ≤ R) (c : V) (w : unitSphere d) :
    c + t • (w : V) ∈ closedBall c R := by
  rwa [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul,norm_coe_unitSphere,
    mul_one,Real.norm_eq_abs]

lemma sphere_diff {t : ℝ} (ht : |t| < R) (hf : ∀ x ∈ closedBall c R, ContDiffAt ℝ 2 f x) :
    HasDerivAt (sphereSum f c) (sphereDiff f c t) t := by
  let F := fun (r : ℝ) (w : unitSphere d) => f (c + r • (w : V))
  let H := fun (r : ℝ) (w : unitSphere d) => fderiv ℝ f (c + r • (w : V)) w
  have hh : ContinuousOn (fderiv ℝ f) (closedBall c R) :=
    fun x hx => ((hf x hx).continuousAt_fderiv (by norm_num)).continuousWithinAt
  obtain ⟨C,hC⟩ := (isCompact_closedBall c R).exists_bound_of_continuousOn hh
  have hc (r : ℝ) : Continuous (fun w : unitSphere d => c + r • (w : V)) := by fun_prop
  have hm (r) (hr : |r| < R) : Continuous (F r) :=
    (show ContinuousOn f (closedBall c R) from fun x hx =>
      (hf x hx).continuousAt.continuousWithinAt).comp_continuous (hc r) (radial_mem hr.le c)
  have hs : {r : ℝ | |r| < R} ∈ 𝓝 t := (isOpen_lt continuous_abs continuous_const).mem_nhds ht
  have hc' : Continuous (H t) :=
    (hh.comp_continuous (hc t) (radial_mem ht.le c)).clm_apply continuous_subtype_val
  have hi : Integrable (F t) (sphereMeasure d) := (hm t ht).integrable_of_hasCompactSupport
    (HasCompactSupport.of_compactSpace _)
  refine (hasDerivAt_integral_of_dominated_loc_of_deriv_le (F := F) (F' := H) (bound := fun _ => C)
    hs (eventually_of_mem hs (fun r hr => (hm r hr).aestronglyMeasurable)) hi
    hc'.aestronglyMeasurable ?_ (integrable_const _) ?_).2
  · filter_upwards with w
    intro r hr
    have hp := hC _ (radial_mem (le_of_lt hr) c w)
    simpa only [norm_coe_unitSphere,mul_one] using
      (fderiv ℝ f (c + r • (w : V))).le_of_opNorm_le hp (w : V)
  · filter_upwards with w
    intro r hr
    have he : HasDerivAt (fun s : ℝ => c + s • (w : V)) (w : V) r := by
      simpa only [one_smul] using (((hasDerivAt_id' r).smul_const (w : V)).const_add c)
    exact ((hf _ (radial_mem (le_of_lt hr) c w)).differentiableAt
      (by norm_num)).hasFDerivAt.comp_hasDerivAt r he

lemma sphere_diff_zero (hd : 0 < d) (ho : IsOpen U) (hf : ∀ x ∈ U, solvesLaplace f x)
    (hr : 0 < R) (hs : closedBall c R ⊆ U) :
    sphereDiff f c R = 0 := by
  have hh : ContDiffOn ℝ 1 (fderiv ℝ f) U :=
    fun x hx => ((hf x hx).1.fderiv_right (by norm_num)).contDiffWithinAt
  have he := integral_ball_ballDiv_center hd ho hh c hr hs
  have hz : EqOn (ballDiv (fderiv ℝ f)) (fun _ => 0) (ball c R) := by
    intro x hx
    have h := hf x (hs (ball_subset_closedBall hx))
    exact (lap_div h.1).trans h.2
  rw [setIntegral_congr_fun measurableSet_ball hz] at he
  simp only [integral_zero,sphereFlux,integral_smul] at he
  exact (smul_eq_zero.mp he.symm).resolve_left (by positivity)

end KS
end Szego.Geometry
