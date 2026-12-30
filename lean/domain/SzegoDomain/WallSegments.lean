import SzegoDomain.LocalHarnack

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

lemma unique_closure (D : SmoothDomain d) : UniqueDiffOn ℝ (closure D.inner) := by
  intro p hp
  by_cases hi : p ∈ D.inner
  · exact (D.isOpen_inner.uniqueDiffOn p hi).mono subset_closure
  have hb : p ∈ frontier D.inner := by rw [D.isOpen_inner.frontier_eq]; exact ⟨hp,hi⟩
  obtain ⟨r,s⟩ := smooth_rolling D
  let c := p - r • D.normal p
  have he : p ∈ closure (ball c r) := by
    rw [closure_ball _ s.pos.ne',mem_closedBall,dist_eq_norm]
    simp only [c,sub_sub_cancel,norm_smul,s.unit _ hb,Real.norm_of_nonneg s.pos.le,mul_one,le_refl]
  have ho : (interior (ball c r)).Nonempty := by
    rw [isOpen_ball.interior_eq]
    exact ⟨c,mem_ball_self s.pos⟩
  exact (uniqueDiffWithinAt_convex (convex_ball c r) ho he).mono ((s.inner_ball p hb).trans subset_closure)

lemma Near.ball_in {D : SmoothDomain d} {x p : V} (h : Near D x p) :
    ball x ‖x-p‖ ⊆ D.inner := by
  intro y hy
  by_contra hi
  have hv := (convex_ball x ‖x-p‖).isPreconnected.intermediate_value
    (mem_ball_self h.pos) hy D.continuous.continuousOn
  obtain ⟨z,hz,he⟩ := hv (show (0:ℝ) ∈ Icc (D.ρ x) (D.ρ y) from
    ⟨(show D.ρ x < 0 from h.1).le,le_of_not_gt hi⟩)
  rw [mem_ball,dist_comm,dist_eq_norm] at hz
  exact not_lt.mpr (h.2.2 _ he) hz

lemma Near.segment {D : SmoothDomain d} {x p y : V} (h : Near D x p)
    {r : ℝ} (s : Rolling D.inner D.normal r) (hr : ‖x-p‖ < r/4)
    (hy : y ∈ D.boundary) (hb : ‖x-y‖ ≤ 2*‖x-p‖) :
    MapsTo (fun t : ℝ => x + t • (y-x)) (Icc 0 1) (closure D.inner) := by
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hsep : Disjoint (ball x ‖x-p‖) (ball (y + r • D.normal y) r) :=
    Set.disjoint_left.mpr fun _ ha hc => s.outer_ball _ hy' hc (subset_closure (h.ball_in ha))
  have hs := (disjoint_ball_ball_iff h.pos s.pos).mp hsep
  rw [dist_eq_norm,← sub_sub] at hs
  have he := parallelogram_law_with_norm ℝ (x-y) (r • D.normal y)
  rw [norm_smul,s.unit y hy',Real.norm_of_nonneg s.pos.le,mul_one] at he
  let b := y - r • D.normal y
  have hx : x ∈ closedBall b r := by
    rw [mem_closedBall,dist_eq_norm,show x-b = x-y+r • D.normal y by unfold b;abel]
    have hp := h.pos
    have hr' := s.pos
    nlinarith [pow_le_pow_left₀ (norm_nonneg _) hb 2,
      pow_le_pow_left₀ (by positivity) hs 2,mul_lt_mul_of_pos_right hr hp]
  have hz : y ∈ closedBall b r := by
    rw [mem_closedBall,dist_eq_norm]
    simp only [b,sub_sub_cancel,norm_smul,s.unit _ hy',Real.norm_of_nonneg s.pos.le,mul_one,le_refl]
  have sub : closedBall b r ⊆ closure D.inner := by
    rw [← closure_ball _ s.pos.ne']
    exact closure_mono (s.inner_ball _ hy')
  intro t ht
  apply sub
  change x + t • (y-x) ∈ closedBall b r
  rw [show x+t • (y-x) = (1-t) • x + t • y by rw [smul_sub,sub_smul,one_smul];abel]
  exact convex_closedBall b r hx hz (sub_nonneg.mpr ht.2) ht.1 (sub_add_cancel _ _)

end KS
end Szego.Geometry
