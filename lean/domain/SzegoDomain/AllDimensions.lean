import SzegoDomain.CoefficientEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open NT Variation
variable {φ F : Space (n+1) → Cl n}

theorem planar_boundary_inverse {Ω : SmoothDomain 2} {p : Space 2}
    (hc : IsPreconnected Ω.inner) (hp : p ∈ Ω.inner) :
    MemLp (Ring.inverse ∘ leftBoundary Ω hp) ⊤ Ω.surfaceMeasure := by
  have : CompleteSpace (Cl 1) := FiniteDimensional.completeSpace ℝ (Cl 1)
  have h : ContinuousOn (Ring.inverse ∘ closed Ω hp) Ω.boundary := by
    intro y hy
    have hu := Plane.unit_of_ne (Counting.szego_wall_free hc hp y hy)
    have hd := contDiffAt_ringInverse ℝ (n := 1) hu.unit
    rw [hu.unit_spec] at hd
    exact hd.continuousAt.comp_continuousWithinAt
      ((closed_cont Ω (by decide) hp).mono (wall_closure Ω) y hy)
  obtain ⟨B,hB⟩ := Ω.isCompact_boundary.exists_bound_of_continuousOn h
  have hv : MemLp (Ring.inverse ∘ closed Ω hp) ⊤ Ω.surfaceMeasure :=
    MemLp.of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn h) B
      (Ω.ae_mem_boundary.mono hB)
  exact hv.ae_eq ((closed_trace Ω (by decide) hp).fun_comp _)

/-- The planar branch of the integrability assertion follows from
pointwise boundary nonvanishing. The high-dimensional branch does not
require nonvanishing at every point. -/
theorem integrability_all (hn : 0 < n) (hc : IsPreconnected D.inner)
    (ha : a ∈ D.inner) (hu : boundaryUnits D ha) :
    let hd : 2 ≤ n+1 := by omega
    (∀ φ : LocalData D, MemLp (firstSquareTerm hd ha φ.val) 2 D.surfaceMeasure) ↔
      MemLp (Ring.inverse ∘ leftBoundary D ha) 2 D.surfaceMeasure := by
  intro hd
  refine (local_tests hd ha (fun _ _ u _ => MemLp u 2 D.surfaceMeasure)).symm.trans ?_
  by_cases he : n = 1
  · subst n
    have hh := planar_boundary_inverse hc ha
    refine iff_of_true (fun φ => ?_) (hh.mono_exponent le_top)
    exact hh.fun_mul ((decode 1).comp_memLp (szegoProjection D (weightLp D ha φ)))
  exact integral_test_iff D (by omega) hu

end Para
namespace KS

lemma power_growth {D : SmoothDomain d} {U : V → Model.Spin d} {m C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hb : ∀ x ∈ D.inner, infDist x D.boundary < R →
      ‖U x‖ ≤ C * (infDist x D.boundary)^(-m)) :
    ∃ k : ℕ, GrowthNear D U k := by
  obtain ⟨k,hk⟩ := exists_nat_gt m
  refine ⟨k,min 1 (R/2),C,lt_min one_pos (half_pos hR),hC,?_⟩
  intro x p hx ht
  have he : infDist x D.boundary = ‖x-p‖ := by
    apply le_antisymm
    · rw [← dist_eq_norm];exact infDist_le_dist_of_mem hx.2.1
    · exact (le_infDist ⟨_,hx.2.1⟩).mpr fun y hy => by rw [dist_eq_norm];exact hx.2.2 y hy
  obtain ⟨h1,h2⟩ := le_min_iff.mp ht
  have hh := hb x hx.1 (by rw [he];linarith)
  rw [he,Real.rpow_neg hx.pos.le] at hh
  have hp : ‖x-p‖^k ≤ ‖x-p‖^m := by
    rw [← Real.rpow_natCast]
    exact Real.rpow_le_rpow_of_exponent_ge hx.pos h1 hk.le
  refine (mul_le_mul hp hh (norm_nonneg _) (Real.rpow_pos_of_pos hx.pos _).le).trans_eq ?_
  rw [mul_left_comm,mul_inv_cancel₀ (Real.rpow_pos_of_pos hx.pos _).ne',mul_one]

theorem one_column_real (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Model.Spin d} {q : Model.Spin d} (hq : q ≠ 0)
    (hh : ∀ x ∈ D.inner, solvesLaplace U x)
    (hi : ∀ x ∈ D.inner, szegoKernel D ha x (U x) = q) {m C R : ℝ}
    (hC : 0 < C) (hR : 0 < R)
    (hb : ∀ x ∈ D.inner, infDist x D.boundary < R →
      ‖U x‖ ≤ C * (infDist x D.boundary)^(-m)) :
    ∃ r : ℝ, 0 < r ∧ D.inner = ball a r := by
  obtain ⟨k,hk⟩ := power_growth hC hR hb
  exact one_column D hd ha hq (fun x hx => (hh x hx).1) (fun x hx => (hh x hx).2) hi hk

end KS
end Szego.Geometry
