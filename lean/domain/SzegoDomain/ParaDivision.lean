import SzegoDomain.ParaClosed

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

def inputLp (D : SmoothDomain (n+1)) (φ : Data n) : OperatorWall D :=
  (wall_l2 D (asData φ).property.continuous.continuousOn).toLp _

lemma inputLp_ae (D : SmoothDomain (n+1)) (φ : Data n) :
    (inputLp D φ : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] asData φ :=
  (wall_l2 D (asData φ).property.continuous.continuousOn).coeFn_toLp

def weightLp (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) :=
  weighted D (szegoTrace D ha).val (asData φ)

def firstTerm (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) (y : W) :=
  Ring.inverse (leftBoundary D ha y) * decode n (szegoProjection D (weightLp D ha φ) y)

def secondTerm (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) (y : W) :=
  conjugate (decode n (rightProjection D 0 (boundaryTurn D 0 (weightLp D ha φ)) y) *
    Ring.inverse (rightBoundary D ha y))

def boundaryUnits (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y)

lemma right_projected_even (D : SmoothDomain d) (j : Fin d) {u : OperatorWall D}
    (he : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg d) :
    ∀ᵐ y ∂D.surfaceMeasure, rightProjection D j u y ∈ evenAlg d := by
  have h : ∀ᵐ y ∂D.surfaceMeasure, turn D j u y ∈ evenAlg d := by
    filter_upwards [turn_ae D j u,he] with y hy hz
    rw [hy];exact rotate_even j hz
  filter_upwards [turn_ae D j (szegoProjection D (turn D j u)),
    projected_even D (Nat.zero_lt_of_lt j.isLt) h] with y hy hz
  rw [rightProjection,hy];exact rotate_even j hz

theorem encode_terms (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (φ : Data n) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y) →
      IsUnit (rightBoundary D ha y) ∧
      encode n (firstTerm D ha φ y) = firstBoundaryTerm D ha (weightLp D ha φ) y ∧
      encode n (secondTerm D ha φ y) = secondBoundaryTerm D 0 ha (weightLp D ha φ) y := by
  have hp := Nat.succ_pos n
  have he : ∀ᵐ y ∂D.surfaceMeasure, weightLp D ha φ y ∈ evenAlg (n+1) :=
    weighted_even D hp ha (asData_even D φ)
  filter_upwards [trace_even D hp ha,right_even D ha,projected_even D hp he,
    right_projected_even D 0 (boundaryTurn_even D 0 he),D.ae_mem_boundary,
    boundaryTurn_ae D 0 (szegoTrace D ha).val] with y hk hl hf hg hy ht
  intro hu
  have h1 : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem hk
  have h2 : encode n (rightBoundary D ha y) = rightBoundaryKernel D 0 ha y := encode_of_mem hl
  have hk' : IsUnit ((szegoTrace D ha).val y) := h1 ▸ (encode_unit_iff _).mpr hu
  have hv : IsUnit (rightBoundary D ha y) := by
    rw [← encode_unit_iff,h2,rightBoundaryKernel,ht]
    exact (right_inverse_trace D 0 hy hk').1
  refine ⟨hv,?_,?_⟩
  · rw [firstTerm,encode_mul,encode_inverse hu,h1,encode_of_mem hf,firstBoundaryTerm]
  · rw [secondTerm,encode_bar,encode_mul,encode_inverse hv,h2,encode_of_mem hg,secondBoundaryTerm]

theorem decomposition (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) (φ : Data n) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y) →
      firstTerm D ha φ y + secondTerm D ha φ y = φ.val y := by
  filter_upwards [encode_terms D ha φ,smooth_division D hd 0 ha (asData φ),
    trace_even D (Nat.succ_pos _) ha] with y ht hs hk
  intro hu
  have h1 : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem hk
  have hk' : IsUnit ((szegoTrace D ha).val y) := h1 ▸ (encode_unit_iff _).mpr hu
  obtain ⟨_,he,he'⟩ := ht hu
  apply represent_injective n
  change encode n _ = encode n _
  rw [map_add,he,he']
  exact hs hk'

end Para
end Szego.Geometry
