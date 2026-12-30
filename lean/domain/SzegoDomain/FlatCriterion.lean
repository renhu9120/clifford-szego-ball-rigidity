import SzegoDomain.UniformNonflat

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

def HarmonicInverse (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  (∀ x ∈ D.inner, IsUnit (szegoKernel D ha x)) ∧
  (∀ x ∈ D.inner, solvesLaplace (Ring.inverse ∘ szegoKernel D ha) x)

def detField (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  fun x => (closedKernel D ha x).det

def NoFlat (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : Prop :=
  ∀ x ∈ D.boundary, HasJet (closure D.inner) (detField D ha) x

variable {ha : a ∈ D.inner}

lemma det_nonzero (hu : IsUnit (szegoKernel D ha x)) :
    (szegoKernel D ha x).det ≠ 0 := by
  have hh := Para.det_prod _ _ (Ring.mul_inverse_cancel _ hu)
  exact fun hz => by rw [hz,abs_zero,zero_mul] at hh;exact zero_ne_one hh

lemma HarmonicInverse.log_harmonic (hi : HarmonicInverse D ha) (hd : 0 < d)
    (hx : x ∈ D.inner) : solvesLaplace (logDet (szegoKernel D ha)) x := by
  have hf := (szego_interior D hd ha hx).1.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have hh := harmonic_of_left D.isOpen_inner (axes_frame d)
    (F := szegoKernel D ha) (fun _ hy => (szego_interior D hd ha hy).2) hx hf
  exact logDet_harmonic ⟨hf,hh⟩ (hi.2 _ hx)
    (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => Ring.inverse_mul_cancel _ (hi.1 y hy))

lemma HarmonicInverse.floor (hi : HarmonicInverse D ha) (hd : 2 ≤ d) (hj : NoFlat D ha) :
    ∃ (m : ℕ) (R C : ℝ), 0 < R ∧ 0 < C ∧ ∀ x p, Near D x p → ‖x-p‖ ≤ R →
      ‖x-p‖^m ≤ C * |(szegoKernel D ha x).det| := by
  let g := fun y => (szegoKernel D ha y).det
  have hn (x) (hx : x ∈ D.inner) : g x ≠ 0 := det_nonzero (hi.1 x hx)
  have hs : ContDiffOn ℝ ∞ (detField D ha) (closure D.inner) := closed_det D hd ha
  have hs' (z) (hz : z ∈ D.inner) : detField D ha z = g z := by
    rw [detField,closed_inner D ha hz]
  have hjet (z) (hz : z ∈ closure D.inner) : HasJet (closure D.inner) (detField D ha) z := by
    by_cases h : z ∈ D.inner
    · exact jet_of_value ((hs' z h).trans_ne (hn z h))
    exact hj z (by rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hz,h⟩)
  obtain ⟨k,r,hr,h⟩ := uniform_sample D.isCompact_closure_inner (unique_closure D) hs hjet
  obtain ⟨B,hb⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hs.continuousOn
  have hm (x) (hx : x ∈ D.inner) : |g x| ≤ |B|+1 := by
    have he := hb x (subset_closure hx)
    rw [hs' _ hx,Real.norm_eq_abs] at he
    exact he.trans ((le_abs_self B).trans (lt_add_one _).le)
  have hd' : 0 < d := by omega
  obtain ⟨C,hC,hc⟩ := power_harnack hd' D.isOpen_inner (g := g)
    (fun _ hx => hi.log_harmonic hd' hx) hn (by positivity) hm
  let K := k*2^d
  refine ⟨K,min r 1,(8:ℝ)^K*C,lt_min hr one_pos,by positivity,?_⟩
  intro y p hy ht
  let t := ‖y-p‖/8
  have hp := hy.pos
  have ht' : 0 < t := by unfold t;positivity
  obtain ⟨ht1,ht2⟩ := le_min_iff.mp ht
  have hin : closedBall y (4*t) ⊆ D.inner :=
    (closedBall_subset_ball (by unfold t;linarith)).trans hy.ball_in
  have hb' : ball y t ⊆ D.inner :=
    (ball_subset_ball (by unfold t;linarith)).trans hy.ball_in
  obtain ⟨z,hz,he⟩ := h y (subset_closure hy.1) t ht' (by unfold t;linarith)
    (by unfold t;linarith) (hb'.trans subset_closure)
  rw [hs' z (hb' hz)] at he
  have h0 := (pow_le_pow_left₀ (by positivity) he (2^d:ℕ)).trans
    (hc y z t ht' hin (mem_ball.mp hz).le)
  rw [← pow_mul] at h0
  change (‖y-p‖/8)^K ≤ C * |g y| at h0
  rw [div_pow,div_le_iff₀' (by positivity),← mul_assoc] at h0
  exact h0

lemma HarmonicInverse.growth (hi : HarmonicInverse D ha) (hd : 2 ≤ d) (hj : NoFlat D ha) :
    ∃ m, GrowthNear D (Ring.inverse ∘ szegoKernel D ha) m := by
  obtain ⟨k,r,C,hr,hC,h⟩ := hi.floor hd hj
  obtain ⟨B,hb⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    ((Para.adjugate_cont d).comp_continuousOn (closed_continuous D hd ha))
  refine ⟨k,r,C*(|B|+1),hr,by positivity,fun y p hy ht => ?_⟩
  have he := hb y (subset_closure hy.1)
  rw [Function.comp_apply,closed_inner D ha hy.1,
    Para.adjugate_identity _ _ (Ring.mul_inverse_cancel _ (hi.1 y hy.1)),
    norm_smul,Real.norm_eq_abs] at he
  refine (mul_le_mul_of_nonneg_right (h _ _ hy ht) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans ((le_abs_self _).trans (lt_add_one _).le)) hC.le

end KS
end Szego.Geometry
