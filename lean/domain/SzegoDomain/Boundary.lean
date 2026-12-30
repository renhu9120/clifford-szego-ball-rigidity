import SzegoDomain.Green
import Szego.Sum

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

/-- All boundary identities used by the abstract rigidity proofs, on the
actual unweighted measure. The complement argument only needs exterior poles. -/
theorem smooth_boundary [CompleteSpace A] [FiniteDimensional ℝ A] (D : SmoothDomain d)
    (hd : 2 ≤ d) (fr : Szego.Frame (axes d) X) :
    BoundaryTheory D.inner D.surfaceMeasure D.normal (sphereArea d) (axes d) X := by
  have hd' : 0 < d := by omega
  have hσ := sphereArea_pos hd'
  constructor
  · obtain ⟨U,ho,hs,_,hn,_⟩ := D.exists_unit_extension
    rw [D.frontier_inner]
    exact fun y hy => (hn.contDiffAt (ho.mem_nhds (hs hy))).of_le (by simp)
  · intro a ha g hg hr
    refine ⟨D.integrable_of_continuousOn ?_,cauchy_extends_right D hd' fr ha hg hr⟩
    have hs : D.boundary ⊆ closure D.inner := by
      rw [← D.frontier_inner];exact frontier_subset_closure
    have hc : ContinuousOn g D.boundary :=
      fun y hy => (hg y (hs hy)).continuousAt.continuousWithinAt
    have hn : ContinuousOn D.normal D.boundary :=
      D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx
    have hk : ContinuousOn (cauchy X d a) D.boundary := by
      intro y hy
      have hne : y ≠ a := fun h => (show D.ρ a < 0 from ha).ne (h ▸ hy)
      exact (cauchy_smooth X hne).continuousAt.continuousWithinAt
    exact hc.mul ((X.continuous.comp_continuousOn hn).mul hk)
  · intro h hh orth
    rw [D.frontier_inner] at hh
    let F := fun y => (sphereArea d)⁻¹ • h y
    have hf (y) (hy : y ∈ D.boundary) : ContDiffAt ℝ 1 F y :=
      (contDiffAt_const (c := (sphereArea d)⁻¹)).smul (hh y hy)
    have hz (z) (hz : z ∉ closure D.inner) : layer D X F z = 0 := by
      have hn (y) (hy : y ∈ closure D.inner) : y ≠ z := fun he => hz (he ▸ hy)
      have eq := (orth (cauchy X d z) (fun y hy => cauchy_C1 (hn y hy) X)
        (fun y hy => cauchy_right fr hd' (hn y (subset_closure hy)))).2
      simp only [layer,F,mul_smul_comm,integral_smul,eq,smul_zero]
    obtain ⟨G,c,s,l,t⟩ := layer_jump D hd fr hf (Q := fun _ => 0) continuousOn_const hz
    refine ⟨G,c,s,l,fun y hy => ?_⟩
    rw [t y hy,add_zero]
    unfold F
    rw [mul_smul_comm,smul_smul,mul_inv_cancel₀ hσ.ne',one_smul]

end Szego.Geometry
