import SzegoDomain.PullbackLimit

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

variable {a : Space d → ℝ}

variable {h : NormalFactor D a} {u : WallMap D} {R : Space d → Space d} {x : Space d}

lemma Approximable.deriv (hu : Approximable h u) (hr : ContDiffAt ℝ ∞ R x)
    (hw : ∀ᶠ y in 𝓝 x, R y ∈ D.boundary) :
    ∃ v : ArrayWall D, (∀ i j, Approximable h (v i j)) ∧
      ∀ᶠ y in 𝓝 x, HasFDerivAt (zeroOff D u ∘ R) (pullDeriv (smoothNormal D a) R v y) y := by
  obtain ⟨f,hf,hj⟩ := hu
  have ht (k : ℕ) (i j : Fin d) : Jets h k (fun n => (f n).tan h i j) :=
    (show Jets h k f ∧ _ from hj (k+1)).2 i j
  have ht0 (i j : Fin d) : ∃ v : WallMap D,
      Tendsto (fun n => tanArray h (f n) i j) atTop (𝓝 v) := ht 0 i j
  choose v hv using ht0
  refine ⟨v,fun i j => ⟨_,hv i j,fun k => ht k i j⟩,?_⟩
  have hr' := (hr.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨r,hp,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (hr'.and hw)
  have ht' : Tendsto (fun n => tanArray h (f n)) atTop (𝓝 v) :=
    tendsto_pi_nhds.mpr fun i => tendsto_pi_nhds.mpr (hv i)
  have hm := pull_uniform h.smooth (isCompact_closedBall x r) (fun y hy => (hb hy).1)
    (fun _ hy => (hb hy).2) ht'
  have hmem : MapsTo R (ball x r) D.boundary := fun y hy => (hb (ball_subset_closedBall hy)).2
  filter_upwards [ball_mem_nhds x hp] with y hy
  refine hasFDerivAt_of_tendstoUniformlyOn (f := fun n => (f n).val ∘ R)
    isOpen_ball (hm.mono ball_subset_closedBall) ?_ ?_ hy
  · intro n z hz
    exact pull_deriv h (f n) ((hb (ball_subset_closedBall hz)).1.differentiableAt (by simp))
      (eventually_of_mem (isOpen_ball.mem_nhds hz) (fun _ ht => hmem ht))
  · intro z hz
    rw [Function.comp_apply,zeroOff_on _ (hmem hz)]
    exact hf.eval (tendsto_const_nhds (x := (⟨R z,hmem hz⟩ : D.boundary)))

lemma Approximable.pullback (hu : Approximable h u) (hr : ContDiffAt ℝ ∞ R x)
    (hw : ∀ᶠ y in 𝓝 x, R y ∈ D.boundary) :
    ContDiffAt ℝ ∞ (zeroOff D u ∘ R) x := by
  rw [contDiffAt_infty]
  intro n
  induction n generalizing u with
  | zero =>
    simp only [Nat.cast_zero,contDiffAt_zero]
    obtain ⟨s,hs,hc⟩ := contDiffAt_zero.mp (hr.of_le (by simp))
    exact ⟨s ∩ {y | R y ∈ D.boundary},inter_mem hs hw,
      (zeroOff_cont D u).comp (hc.mono inter_subset_left) (fun _ hy => hy.2)⟩
  | succ n ih =>
    obtain ⟨v,hv,he⟩ := hu.deriv hr hw
    rw [Nat.cast_succ,contDiffAt_succ_iff_hasFDerivAt]
    exact ⟨_,⟨_,he,fun _ ht => ht⟩,pull_reg h.smooth hr n (fun i j => ih (hv i j))⟩

theorem trace_extension (D : SmoothDomain d) (hd : 2 ≤ d)
    {z p : V} (hz : z ∈ D.inner) (hp : p ∈ D.boundary) :
    ∃ G : V → Ops d, ContDiffAt ℝ ∞ G p ∧
      ∀ᶠ x in 𝓝 p, x ∈ D.boundary → G x = continuousTrace D hz x := by
  obtain ⟨_,hn⟩ := normal_factor D
  obtain ⟨R,hr,hw,he⟩ := local_retraction D hp
  refine ⟨_,(smooth_approximation hn hd hz).pullback hr hw,?_⟩
  filter_upwards [he] with y hy hby
  rw [Function.comp_apply,hy hby,zeroOff_on _ hby]
  rfl

end KS
end Szego.Geometry
