import SzegoDomain.BellProfileLog

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

def bellSlope (Ω : SmoothDomain 2) (p x : E) :=
  -curvature Ω x - 2 * flux Ω.normal p x 2

lemma curvature_cont (Ω : SmoothDomain 2) : ContinuousOn (curvature Ω) Ω.boundary := by
  intro y hy
  have hn := normal_smooth hy
  have ht : ContinuousAt (tangent Ω) y :=
    point.continuous.continuousAt.comp
      (continuousAt_const.mul (point.symm.continuous.continuousAt.comp hn.continuousAt))
  have hd := hn.continuousAt_fderiv (by simp)
  exact (ht.inner (hd.clm_apply ht)).continuousWithinAt

lemma bellSlope_cont (hp : p ∈ Ω.inner) : ContinuousOn (bellSlope Ω p) Ω.boundary := by
  have hf : ContinuousOn (fun y => flux Ω.normal p y 2) Ω.boundary := by
    intro y hy
    have ht : ContinuousAt (fun z => p-z) y := continuousAt_const.sub continuousAt_id
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (not_pole hp hy).symm)
    exact (((normal_smooth hy).continuousAt.inner ht).div (ht.norm.pow 2)
      (pow_ne_zero _ hn)).continuousWithinAt
  exact (curvature_cont Ω).neg.sub (continuousOn_const.mul hf)

theorem poleBell_profile (hp : p ∈ Ω.inner) (hΩ : IsPreconnected Ω.inner) (hc : ‖c‖ = 1) :
    Profile Ω (fun x => ‖poleBell hp c x‖^2) (bellSlope Ω p) := by
  have hs := poleBell_smooth hp c
  exact ⟨(hs.norm_sq ℝ).of_le (by simp),fun _ _ => sq_nonneg _,poleBell_ae hp hΩ hc,
    fun _ hy => log_profile hs (fun _ hz => poleBell_hol hp c hz) hy,bellSlope_cont hp,
    fun _ hy => poleBell_flux hp hc hy⟩


end Szego.Geometry.Para.Plane
