import SzegoDomain.PositiveDeterminant

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Variation
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {a : Space d} {ha : a ∈ D.inner}

theorem determinant_barrier (hd : 2 ≤ d) (hc : IsPreconnected D.inner)
    (ha : a ∈ D.inner) (hi : HarmonicInverse D ha) :
    ∃ C₀ : ℝ, ∀ x ∈ D.inner,
      0 < (szegoKernel D ha x).det ∧ 1 ≤ C₀ - Real.log (szegoKernel D ha x).det ∧
        solvesLaplace (fun y => C₀ - Real.log (szegoKernel D ha y).det) x := by
  have hp : 0 < d := by omega
  obtain ⟨B,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (closed_det D hd ha).continuousOn
  refine ⟨1 + Real.log (|B|+1),fun y hy => ?_⟩
  have hh := kernel_det_pos hp hc ha hi.1 hy
  refine ⟨hh,?_,harmonic_difference (hi.log_harmonic hp hy) _⟩
  have hw := hB y (subset_closure hy)
  rw [closed_inner D ha hy,Real.norm_of_nonneg hh.le] at hw
  have he := Real.log_le_log hh (hw.trans ((le_abs_self B).trans (lt_add_one _).le))
  linarith

end Szego.Geometry.Variation
namespace Szego.Geometry.Para
open KS Variation
variable {n : ℕ} {D : SmoothDomain (n+1)} {a x : Space (n+1)} {ha : a ∈ D.inner}

theorem actual_determinant_positive (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hu : ∀ y ∈ D.inner, IsUnit (kernel D ha y)) (hx : x ∈ D.inner) :
    0 < (encode n (kernel D ha x)).det := by
  rw [encode_kernel D ha hx]
  refine kernel_det_pos (Nat.succ_pos _) hc ha ?_ hx
  intro y hy
  rw [← encode_kernel D ha hy]
  exact (encode_unit_iff _).mpr (hu y hy)

theorem OpenHarmonic.positive_log (hi : OpenHarmonic D ha)
    (hn : 1 < n) (hc : IsPreconnected D.inner) :
    let g := fun y => (encode n (kernel D ha y)).det
    ∃ C₀ : ℝ, ∀ x ∈ D.inner, 0 < g x ∧ 1 ≤ C₀ - Real.log (g x) ∧
      solvesLaplace (fun y => C₀ - Real.log (g y)) x := by
  intro g
  obtain ⟨C,h⟩ := determinant_barrier (by omega) hc ha hi.lift
  refine ⟨C,fun y hy => ?_⟩
  have he (z) (hz : z ∈ D.inner) : g z = (szegoKernel D ha z).det := by
    unfold g;rw [encode_kernel D ha hz]
  obtain ⟨hp,hb,hl⟩ := h _ hy
  refine ⟨(he y hy).symm ▸ hp,?_,?_⟩
  · rwa [he y hy]
  · have hw : (fun z => C - Real.log (g z)) =ᶠ[𝓝 y]
        (fun z => C - Real.log (szegoKernel D ha z).det) :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hy) (fun z hz => by
        dsimp only
        rw [he z hz])
    exact ⟨hl.1.congr_of_eventuallyEq hw,(lap_congr hw).trans hl.2⟩

end Szego.Geometry.Para
