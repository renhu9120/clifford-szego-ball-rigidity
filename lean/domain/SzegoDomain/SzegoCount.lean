import SzegoDomain.PlanarIndexFinite
import SzegoDomain.BellCounting

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

theorem szego_counted (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    Counted D (szegoC hp) :=
  ⟨hD,szegoC_smooth hp,fun _ hz => szego_hol hp hz,
    fun _ hy => (szegoC_ne hp).mpr (szego_wall_free hD hp _ hy)⟩

theorem szego_flux (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    (∫ x, logFlux D (szegoC hp) x ∂D.surfaceMeasure) =
      2 * sphereArea 2 * (↑(walls D - 1) : ℝ) := by
  rw [szego_total hp (szego_wall_free hD hp) (garabedian_free hD hp),bell_total hD hp,
    Nat.cast_sub (walls_pos D),Nat.cast_one]
  ring

lemma no_zeros_iff (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    zeroCount (szego_counted hD hp) = 0 ↔ ZeroFree hp := by
  let h := szego_counted hD hp
  rw [zeroCount,Finset.sum_eq_zero_iff_of_nonneg (fun _ _ => Nat.zero_le _)]
  constructor
  · intro hz
    refine ⟨fun y hy => ?_,garabedian_free hD hp⟩
    by_cases hi : y ∈ D.inner
    · apply (szegoC_ne hp).mp
      intro he
      have hm : y ∈ zeros D (szegoC hp) := ⟨hi,he⟩
      exact (h.order_pos hm).ne' (hz y (h.finite.mem_toFinset.mpr hm))
    exact szego_wall_free hD hp y (by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hy,hi⟩)
  · intro hv y hy
    have he := h.finite.mem_toFinset.mp hy
    exact False.elim ((szegoC_ne hp).mpr (hv.1 y (subset_closure he.1)) he.2)

theorem zero_free_iff (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    ZeroFree hp ↔ First D hp ∧ Both D hp := by
  rw [first_iff (szego_wall_free hD hp) (garabedian_free hD hp),both_iff (szego_wall_free hD hp)]
  exact ⟨fun h => ⟨h,h⟩,fun h => h.1⟩


end Szego.Geometry.Counting
