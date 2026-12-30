import SzegoDomain.DirectExpansionFactor

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def shiftedR (ha : a ∈ D.inner) (p : ℝ × W) := remainderField ha (a + p.1 • p.2)
def scaledDen (ha : a ∈ D.inner) (p : ℝ × W) :=
  1 - p.1^n • (leading p.2 * shiftedR ha p)
def profile (ha : a ∈ D.inner) (p : ℝ × W) :=
  Ring.inverse (scaledDen ha p) * (leading p.2 * shiftedR ha p) * leading p.2

lemma leading_reg {z : W} (hz : z ≠ 0) : ContDiffAt ℝ 2 leading z :=
  (contDiffAt_const.mul ((contDiffAt_id.norm ℝ hz).pow _)).smul (regPara n).contDiff.contDiffAt

lemma profile_reg (hn : 1 < n) (ha : a ∈ D.inner) {v : W} (hv : ‖v‖ = 1) :
    ContDiffAt ℝ 2 (profile ha) (0,v) := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let u : ℝ × W := (0,v)
  have hs : ContDiffAt ℝ 2 (remainderField ha) a :=
    (decode n).contDiff.contDiffAt.comp a
      ((rightField_inner D 0 _ ha).1.of_le (by simp))
  have hR : ContDiffAt ℝ 2 (shiftedR ha) u := by
    have he : ContDiffAt ℝ 2 (remainderField ha) (a+u.1 • u.2) := by simpa [u] using hs
    exact he.comp u (contDiffAt_const.add (contDiffAt_fst.smul contDiffAt_snd))
  have hL : ContDiffAt ℝ 2 (fun p : ℝ × W => leading p.2) u :=
    (leading_reg (show u.2 ≠ 0 from norm_ne_zero_iff.mp (hv.trans_ne one_ne_zero))).comp u
      contDiffAt_snd
  have hD : ContDiffAt ℝ 2 (scaledDen ha) u := contDiffAt_const.sub
    ((contDiffAt_fst.pow n).smul (hL.mul hR))
  have hu : IsUnit (scaledDen ha u) := by simp [scaledDen,u,zero_pow (by omega : n ≠ 0)]
  have hi := contDiffAt_ringInverse ℝ (n := 2) hu.unit
  rw [hu.unit_spec] at hi
  exact ((hi.comp u hD).mul (hL.mul hR)).mul hL

lemma bound_hessian {X Z : Type} [NormedAddCommGroup X] [NormedSpace ℝ X]
    [NormedAddCommGroup Z] [NormedSpace ℝ Z] {H : X → Z} {K : Set X} (hk : IsCompact K)
    (hu : ∀ p ∈ K, ContDiffAt ℝ 2 H p) : ∃ C : ℝ, ∀ p ∈ K, ‖hess H p‖ ≤ C := by
  have hcont : ContinuousOn (hess H) K := by
    intro p hp
    exact (((hu p hp).fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).continuousAt_fderiv
      one_ne_zero).continuousWithinAt
  exact hk.exists_bound_of_continuousOn (f := hess H) hcont

lemma profile_tube (hn : 1 < n) (ha : a ∈ D.inner) :
    ∃ r B : ℝ, 0 < r ∧ 0 < B ∧ ∀ t, 0 < t → t ≤ r → ∀ v : W, ‖v‖ = 1 →
      ContDiffAt ℝ 2 (profile ha) (t,v) ∧ ‖profile ha (t,v)‖ ≤ B ∧
      ‖hess (profile ha) (t,v)‖ ≤ B := by
  let U := {p | ContDiffAt ℝ 2 (profile ha) p}
  have ho : IsOpen U := isOpen_iff_mem_nhds.mpr fun _ hu =>
    (show ContDiffAt ℝ 2 (profile ha) _ from hu).eventually (by simp)
  let S := sphere (0:W) 1
  have hs : IsCompact S := isCompact_sphere _ _
  have hh : ({0} : Set ℝ) ×ˢ S ⊆ U := by
    rintro ⟨t,v⟩ ⟨ht,hv⟩
    change t = 0 at ht
    change v ∈ sphere (0:W) 1 at hv
    rw [mem_sphere,dist_zero_right] at hv
    subst t;exact profile_reg hn ha hv
  obtain ⟨I,T,hI,_,hz,hT,hU⟩ := generalized_tube_lemma isCompact_singleton hs ho hh
  obtain ⟨r,hr,hr'⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (hI.mem_nhds (hz (mem_singleton _)))
  let K := closedBall (0:ℝ) r ×ˢ S
  have hk : IsCompact K := (isCompact_closedBall _ _).prod hs
  have hu (p) (hp : p ∈ K) : ContDiffAt ℝ 2 (profile ha) p :=
    hU ⟨hr' hp.1,hT hp.2⟩
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn
    (f := profile ha) (fun p hp => (hu p hp).continuousAt.continuousWithinAt)
  obtain ⟨C,hC⟩ := bound_hessian hk hu
  refine ⟨r,|B|+|C|+1,hr,by positivity,fun t ht ht' v hv => ?_⟩
  have hp : (t,v) ∈ K := ⟨by rwa [mem_closedBall,dist_zero_right,Real.norm_of_nonneg ht.le],
    by unfold S;rw [mem_sphere,dist_zero_right];exact hv⟩
  exact ⟨hu _ hp,(hB _ hp).trans (by linarith [le_abs_self B,abs_nonneg C]),
    (hC _ hp).trans (by linarith [le_abs_self C,abs_nonneg B])⟩


end Szego.Geometry.Para.Direct
