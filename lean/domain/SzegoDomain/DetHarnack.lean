import SzegoDomain.SegmentGrowth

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

lemma harmonic_difference {f : V → ℝ} {x : V} (hf : solvesLaplace f x) (b : ℝ) :
    solvesLaplace (fun z => b - f z) x := by
  have hg : ContDiffAt ℝ 2 (fun z => b - f z) x := contDiffAt_const.sub hf.1
  refine ⟨hg,?_⟩
  have he := lap_add (b := axes d) hf.1 hg
  simp only [add_sub_cancel,hf.2,zero_add] at he
  rw [← he]
  unfold lap pd
  simp

lemma power_harnack (hd : 0 < d) (ho : IsOpen U) {g : V → ℝ}
    (hf : ∀ x ∈ U, solvesLaplace (fun z => Real.log (g z)) x)
    (hn : ∀ x ∈ U, g x ≠ 0) {b : ℝ} (hb : 0 < b) (hg : ∀ x ∈ U, |g x| ≤ b) :
    ∃ C : ℝ, 0 < C ∧ ∀ (x y : V) (r : ℝ), 0 < r → closedBall x (4*r) ⊆ U →
      dist y x ≤ r → |g y|^(2^d:ℕ) ≤ C * |g x| := by
  let K := (2^d : ℕ)
  let C := Real.exp (((K:ℝ)-1)*Real.log b)
  have hC : 0 < C := Real.exp_pos _
  let H := fun z => Real.log b - Real.log (g z)
  have hh (x) (hx : x ∈ U) : solvesLaplace H x := harmonic_difference (hf x hx) _
  have hp (x) (hx : x ∈ U) : 0 ≤ H x := by
    have he := Real.log_le_log (abs_pos.mpr (hn x hx)) (hg x hx)
    rw [Real.log_abs] at he
    exact sub_nonneg.mpr he
  refine ⟨C,hC,?_⟩
  intro x y r hr hs hy
  have hx := abs_pos.mpr (hn x (hs (mem_closedBall_self (by positivity))))
  have hy' := abs_pos.mpr (hn y (hs (mem_closedBall.mpr (by linarith))))
  have hl : H x ≤ (K:ℝ)*H y := by
    simpa only [K,Nat.cast_pow,Nat.cast_ofNat] using local_harnack hd ho hh hp hr hs hy
  change |g y|^K ≤ C * |g x|
  rw [← Real.log_le_log_iff (by positivity) (by positivity),Real.log_pow,
    Real.log_mul hC.ne' hx.ne',Real.log_abs,Real.log_abs,show Real.log C = _ from Real.log_exp _]
  unfold H at hl
  linarith

end KS
namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma szego_units (D : SmoothDomain (n+1)) {a : W} {ha : a ∈ D.inner}
    (hi : InteriorInverse D ha) {x : W} (hx : x ∈ D.inner) : IsUnit (szegoKernel D ha x) := by
  rw [← encode_kernel D ha hx]
  exact (encode_unit_iff _).mpr (hi.2.1 x hx)

theorem det_comparison (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    ∃ C : ℝ, 0 < C ∧ ∀ x p y, Near D x p → dist y x ≤ ‖x-p‖/8 →
      |(closedKernel D ha y).det|^(2^(n+1):ℕ) ≤ C * |(szegoKernel D ha x).det| := by
  let g := fun y => (szegoKernel D ha y).det
  have h₀ (x) (hx : x ∈ D.inner) : g x ≠ 0 := by
    let F := szegoKernel D ha x
    have hh := det_prod F (Ring.inverse F) (Ring.mul_inverse_cancel _ (szego_units D hi hx))
    exact fun hz => by rw [show F.det = 0 from hz,abs_zero,zero_mul] at hh;exact zero_ne_one hh
  obtain ⟨B,hb⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (closed_det D (by omega) ha).continuousOn
  have hm (x) (hx : x ∈ D.inner) : |g x| ≤ |B|+1 := by
    have he := hb x (subset_closure hx)
    rw [closed_inner D ha hx,Real.norm_eq_abs] at he
    exact he.trans ((le_abs_self B).trans (lt_add_one _).le)
  obtain ⟨C,hC,h⟩ := power_harnack (by omega : 0 < n+1) D.isOpen_inner
    (fun _ hx => interior_log_harmonic D hi hx) h₀ (by positivity) hm
  refine ⟨C,hC,fun x p y hx hy => ?_⟩
  have hp := hx.pos
  have hs : closedBall x (4*(‖x-p‖/8)) ⊆ D.inner :=
    (closedBall_subset_ball (by linarith)).trans hx.ball_in
  rw [closed_inner D ha (hs (mem_closedBall.mpr (by linarith)))]
  exact h x y _ (by positivity) hs hy

end Para
end Szego.Geometry
