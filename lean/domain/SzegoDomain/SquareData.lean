import SzegoDomain.SixConditions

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

abbrev SquareData (D : SmoothDomain (n+1)) := {φ : W → Cl n // MemLp φ 2 D.surfaceMeasure}

def includeSmooth (D : SmoothDomain (n+1)) (φ : Data n) : SquareData D :=
  ⟨φ.val,wall_l2 D φ.property.continuous.continuousOn⟩

lemma weighted_square (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    MemLp (fun y => (szegoTrace D ha).val y * encode n (φ.val y)) 2 D.surfaceMeasure := by
  obtain ⟨C,hC⟩ := KS.kernel_bounded D hd ha
  have hm := (encode n).comp_memLp' φ.property
  apply hm.of_le_mul (c := C)
  · exact (Lp.memLp (szegoTrace D ha).val).aestronglyMeasurable.mul hm.aestronglyMeasurable
  · filter_upwards [hC] with y hy
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hy (norm_nonneg _))

def squareWeight (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) : OperatorWall D :=
  (weighted_square hd ha φ).toLp _

lemma squareWeight_ae (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    (squareWeight hd ha φ : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure]
      fun y => (szegoTrace D ha).val y * encode n (φ.val y) :=
  (weighted_square hd ha φ).coeFn_toLp

lemma squareWeight_even (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    ∀ᵐ y ∂D.surfaceMeasure, squareWeight hd ha φ y ∈ evenAlg (n+1) := by
  filter_upwards [squareWeight_ae hd ha φ,trace_even D (Nat.succ_pos _) ha] with y hy he
  rw [hy]
  exact (evenAlg _).mul_mem he (represent_even _)

lemma smooth_weight_eq (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : Data n) :
    squareWeight hd ha (includeSmooth D φ) = weightLp D ha φ := by
  apply Lp.ext
  filter_upwards [squareWeight_ae hd ha (includeSmooth D φ),
    weighted_ae D (szegoTrace D ha).val (asData φ)] with y hy he
  exact hy.trans he.symm

def leftSquare (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :=
  decode n ∘ hardyField D (coords (n+1)) (projected D (squareWeight hd ha φ))

def rightSquare (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :=
  decode n ∘ rightField D 0 (rightProjection D 0 (boundaryTurn D 0 (squareWeight hd ha φ)))

lemma smooth_left_eq (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : Data n) :
    leftSquare hd ha (includeSmooth D φ) = leftInput D ha φ := by
  rw [leftSquare,smooth_weight_eq]
  rfl

lemma smooth_right_eq (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : Data n) :
    rightSquare hd ha (includeSmooth D φ) = rightInput D ha φ := by
  rw [rightSquare,smooth_weight_eq]
  rfl

def firstSquareTerm (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) (y : W) :=
  Ring.inverse (leftBoundary D ha y) * decode n (szegoProjection D (squareWeight hd ha φ) y)

def secondSquareTerm (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) (y : W) :=
  conjugate (decode n (rightProjection D 0 (boundaryTurn D 0 (squareWeight hd ha φ)) y) *
    Ring.inverse (rightBoundary D ha y))

theorem encode_square_terms (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y) →
      IsUnit (rightBoundary D ha y) ∧
      encode n (firstSquareTerm hd ha φ y) = firstBoundaryTerm D ha (squareWeight hd ha φ) y ∧
      encode n (secondSquareTerm hd ha φ y) = secondBoundaryTerm D 0 ha (squareWeight hd ha φ) y := by
  have hp := Nat.succ_pos n
  have he : ∀ᵐ y ∂D.surfaceMeasure, squareWeight hd ha φ y ∈ evenAlg (n+1) :=
    squareWeight_even hd ha φ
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
  · rw [firstSquareTerm,encode_mul,encode_inverse hu,h1,encode_of_mem hf,firstBoundaryTerm]
  · rw [secondSquareTerm,encode_bar,encode_mul,encode_inverse hv,h2,encode_of_mem hg,secondBoundaryTerm]

theorem square_decomposition (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : SquareData D) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit (leftBoundary D ha y) →
      firstSquareTerm hd ha φ y + secondSquareTerm hd ha φ y = φ.val y := by
  filter_upwards [encode_square_terms hd ha φ,boundary_division D hd 0 ha (φ := fun y => encode n (φ.val y)) (squareWeight_ae hd ha φ),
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
