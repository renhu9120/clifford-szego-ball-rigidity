import SzegoDomain.DeterminantFloor

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
open KS

/-- A vanishing finite jet forces a little-o bound at that order.
The estimate is local to the given point. -/
lemma flat_bound {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : E → ℝ} {p : E} {m : ℕ} (hf : ContDiffAt ℝ m f p)
    (hz : ∀ j ≤ m, iteratedFDeriv ℝ j f p = 0) {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∀ y ∈ ball p r, |f y| ≤ ε*‖y-p‖^m := by
  have htop : ∀ᶠ y in 𝓝 p, ‖iteratedFDeriv ℝ m f y‖ < ε := by
    have hc := (hf.continuousAt_iteratedFDeriv (k := m) le_rfl).norm
    exact hc.eventually (gt_mem_nhds (by dsimp only;rw [hz _ le_rfl,norm_zero];exact he))
  have hdiff : ∀ᶠ y in 𝓝 p, ContDiffAt ℝ m f y := hf.eventually (by simp)
  obtain ⟨r,hr,h⟩ := Metric.mem_nhds_iff.mp (htop.and hdiff)
  have est (i : ℕ) (hi : i ≤ m) (y : E) (hy : y ∈ ball p r) :
      ‖iteratedFDeriv ℝ (m-i) f y‖ ≤ ε*‖y-p‖^i := by
    induction i generalizing y with
    | zero => simpa using (h hy).1.le
    | succ i ih =>
      let j := m-(i+1)
      let g := iteratedFDeriv ℝ j f
      have hj : j < m := by unfold j;omega
      have hs : closedBall p ‖y-p‖ ⊆ ball p r :=
        closedBall_subset_ball (by rwa [← dist_eq_norm])
      have hd (x) (hx : x ∈ closedBall p ‖y-p‖) : DifferentiableAt ℝ g x :=
        (h (hs hx)).2.differentiableAt_iteratedFDeriv (by exact_mod_cast hj)
      have hh (x) (hx : x ∈ closedBall p ‖y-p‖) : ‖fderiv ℝ g x‖ ≤ ε*‖y-p‖^i := by
        unfold g
        rw [norm_fderiv_iteratedFDeriv,show j+1=m-i by unfold j;omega]
        refine (ih (by omega) x (hs hx)).trans ?_
        rw [mem_closedBall,dist_eq_norm] at hx
        gcongr
      have h1 := (convex_closedBall p ‖y-p‖).norm_image_sub_le_of_norm_fderiv_le hd hh
        (mem_closedBall_self (norm_nonneg _)) (show y ∈ closedBall p ‖y-p‖ by
          rw [mem_closedBall,dist_eq_norm])
      have h0 : g p = 0 := hz _ hj.le
      rw [h0,sub_zero,mul_assoc,← pow_succ] at h1
      exact h1
  refine ⟨r,hr,fun y hy => ?_⟩
  have H := est m le_rfl y hy
  generalize hh : m - m = k at H
  have hk : k = 0 := hh.symm.trans (Nat.sub_self _)
  clear hh
  subst k
  simpa only [norm_iteratedFDeriv_zero,Real.norm_eq_abs] using H

theorem not_flat (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) {p : W} (hp : p ∈ D.boundary)
    {f : W → ℝ} (he : EqOn f (fun y => (closedKernel D ha y).det) D.boundary)
    (hf : ContDiffAt ℝ (detOrder (n+1)) f p) :
    ∃ j ≤ detOrder (n+1), iteratedFDeriv ℝ j f p ≠ 0 := by
  by_contra! hz
  let m := detOrder (n+1)
  obtain ⟨R,C,hR,hC,h⟩ := determinant_floor D hn hi
  obtain ⟨r,hr,ht⟩ := flat_bound hf hz (by positivity : (0:ℝ) < 1/(2*C))
  let t := min r R
  have hp' : 0 < t := lt_min hr hR
  obtain ⟨y,hy,hb,hl⟩ := h p hp t hp' (min_le_right _ _)
  have h1 := ht y (ball_subset_ball (min_le_left _ _) hb)
  rw [he hy] at h1
  rw [mem_ball,dist_eq_norm] at hb
  have h2 := hl.trans (mul_le_mul_of_nonneg_left h1 hC.le)
  have he' : C*(1/(2*C)*‖y-p‖^m) = ‖y-p‖^m/2 := by field_simp
  change t^m ≤ C*(1/(2*C)*‖y-p‖^m) at h2
  rw [he'] at h2
  linarith [pow_le_pow_left₀ (norm_nonneg _) hb.le m,pow_pos hp' m]

end Para
end Szego.Geometry
