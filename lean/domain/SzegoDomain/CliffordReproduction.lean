import SzegoDomain.PlanarClassification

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

theorem reproduce_left (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    (hm : MemLp φ 2 D.surfaceMeasure) (hf : CliffordPair .left D F φ) :
    (∫ y, conjugate (leftBoundary D ha y) * φ y ∂D.surfaceMeasure) = F a := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  obtain ⟨u,hu⟩ := all_coordinates .left hm
  obtain ⟨hv,he⟩ := hf.recovery hd hu
  have hk := (barMap n).comp_memLp' ((decode n).comp_memLp (szegoTrace D ha).val)
  have hi : Integrable (fun y => conjugate (leftBoundary D ha y) * φ y) D.surfaceMeasure := by
    rw [← barMap_eq]
    exact hk.integrable_mul hm
  have hh : F a = decode n (∫ y, Model.trans (n+1) ((szegoTrace D ha).val y)*u y ∂D.surfaceMeasure) :=
    (he ha).symm.trans (congrArg (decode n) (hardy_reproducing D ha ⟨u,hv⟩).symm)
  rw [hh,← (decode n).integral_comp_comm (inner_integrable D _ _)]
  apply integral_congr_ae
  filter_upwards [trace_even D (Nat.succ_pos n) ha,hu] with y hy hz
  have hw : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem hy
  change u y = encode n (φ y) at hz
  rw [hz,← hw,← encode_bar,← encode_mul,decode_encode]

theorem weighted_terms (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (hu : boundaryUnits D ha)
    (u : SquareData D) :
    let v := squareWeight hd ha u
    (encode n ∘ (fun y => leftBoundary D ha y * firstSquareTerm hd ha u y)
      =ᶠ[MeasureTheory.ae D.surfaceMeasure] szegoProjection D v) ∧
    (encode n ∘ (fun y => leftBoundary D ha y * secondSquareTerm hd ha u y)
      =ᶠ[MeasureTheory.ae D.surfaceMeasure] (v - szegoProjection D v : OperatorWall D)) := by
  intro v
  have he : ∀ᵐ y ∂D.surfaceMeasure,
      encode n (leftBoundary D ha y * firstSquareTerm hd ha u y) = szegoProjection D v y ∧
      encode n (leftBoundary D ha y * secondSquareTerm hd ha u y) = (v - szegoProjection D v : OperatorWall D) y := by
    filter_upwards [hu,trace_even D (Nat.succ_pos _) ha,encode_square_terms hd ha u,
      second_boundary_formula D hd 0 ha v,Lp.coeFn_sub v (szegoProjection D v)] with y hy hk hs ht hv
    have hw : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem hk
    have hn : IsUnit ((szegoTrace D ha).val y) := hw ▸ (encode_unit_iff _).mpr hy
    obtain ⟨_,h1,h2⟩ := hs hy
    change encode n (secondSquareTerm hd ha u y) = secondBoundaryTerm D 0 ha v y at h2
    rw [encode_mul,encode_mul,hw,h1,h2,firstBoundaryTerm,ht hn,
      ← mul_assoc,← mul_assoc,Ring.mul_inverse_cancel _ hn,one_mul,one_mul,hv]
    exact ⟨rfl,rfl⟩
  exact ⟨he.mono fun _ h => h.1,he.mono fun _ h => h.2⟩

theorem weighted_orthogonality (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (hu : boundaryUnits D ha)
    (u : SquareData D) :
    let f := fun y => leftBoundary D ha y * firstSquareTerm hd ha u y
    let g := fun y => leftBoundary D ha y * secondSquareTerm hd ha u y
    MemLp f 2 D.surfaceMeasure ∧ MemLp g 2 D.surfaceMeasure ∧
    (∫ y, coefficientPair (f y) (g y) ∂D.surfaceMeasure) = 0 := by
  obtain ⟨h₁,h₂⟩ := weighted_terms hd ha hu u
  have he := projection_orthogonal D (squareWeight hd ha u)
  rw [inner_transfer D h₁ h₂] at he
  exact ⟨mem_of_rep D h₁,mem_of_rep D h₂,(mul_eq_zero.mp he).resolve_left (by positivity)⟩


end Para
end Szego.Geometry
