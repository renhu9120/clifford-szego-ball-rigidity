import SzegoDomain.SquareHarmonic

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

def SquareFirst (hd : 2 ≤ n+1) (ha : a ∈ D.inner) : Prop :=
  ∃ A : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧
    ∀ φ : SquareData D, ∀ x ∈ D.inner, solvesLaplace (fun y => A y * leftSquare hd ha φ y) x

/-- Condition (iii), with the product in the second summand in the
order used in the original right projection formula. -/
def SquareBoth (hd : 2 ≤ n+1) (ha : a ∈ D.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧ inverseTrace D (rightBoundary D ha) B ∧
    ∀ φ : SquareData D, ∀ x ∈ D.inner, solvesLaplace
      (fun y => A y * leftSquare hd ha φ y + conjugate (rightSquare hd ha φ y * B y)) x

def SquareInterior (hd : 2 ≤ n+1) (ha : a ∈ D.inner) : Prop :=
  boundaryUnits D ha ∧
  (∀ x ∈ D.inner, IsUnit (kernel D ha x)) ∧
  (∀ x ∈ D.inner, solvesLaplace (Ring.inverse ∘ kernel D ha) x) ∧
  ∀ φ : SquareData D, MemLp (firstSquareTerm hd ha φ) 2 D.surfaceMeasure

def SquareOrthogonal (hd : 2 ≤ n+1) (ha : a ∈ D.inner) : Prop :=
  boundaryUnits D ha ∧ ∀ φ : SquareData D,
    MemLp (firstSquareTerm hd ha φ) 2 D.surfaceMeasure ∧
    MemLp (secondSquareTerm hd ha φ) 2 D.surfaceMeasure ∧
    (∫ y, coefficientPair (firstSquareTerm hd ha φ y) (secondSquareTerm hd ha φ y) ∂D.surfaceMeasure) = 0

def SquareSeparate (hd : 2 ≤ n+1) (ha : a ∈ D.inner) : Prop :=
  ∃ A B : W → Cl n, inverseTrace D (leftBoundary D ha) A ∧ inverseTrace D (rightBoundary D ha) B ∧
    ∀ φ : SquareData D, ∀ x ∈ D.inner,
      solvesLaplace (fun y => A y * leftSquare hd ha φ y) x ∧
      solvesLaplace (fun y => conjugate (rightSquare hd ha φ y * B y)) x

theorem centre_square_orthogonal (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    SquareOrthogonal hd ha := by
  obtain ⟨c,hc,hw,_⟩ := kernel_centre D hd ha hr he
  have hu : boundaryUnits D ha := hw.mono fun _ hy => by rw [hy]; exact scalar_unit hc.ne'
  refine ⟨hu,?_⟩
  intro φ
  let H := (encode n).comp_memLp' φ.property
  let u := H.toLp _
  have hv : (squareWeight hd ha φ : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure]
      fun y => (szegoTrace D ha).val y * u y := by
    filter_upwards [H.coeFn_toLp,squareWeight_ae hd ha φ] with y hy hz
    exact hz.trans (congrArg ((szegoTrace D ha).val y * ·) hy.symm)
  obtain ⟨h1,h2⟩ := centre_term_values D hd 0 ha hr he u _ hv
  have hf : encode n ∘ firstSquareTerm hd ha φ =ᶠ[ae D.surfaceMeasure] szegoProjection D u := by
    filter_upwards [hu,encode_square_terms hd ha φ,h1] with y hy ht hz
    exact (ht hy).2.1.trans hz
  have hg : encode n ∘ secondSquareTerm hd ha φ =ᶠ[ae D.surfaceMeasure]
      (u - szegoProjection D u : OperatorWall D) := by
    filter_upwards [hu,encode_square_terms hd ha φ,h2] with y hy ht hz
    exact (ht hy).2.2.trans hz
  have hp := projection_orthogonal D u
  rw [inner_transfer D hf hg] at hp
  exact ⟨mem_of_rep D hf,mem_of_rep D hg,(mul_eq_zero.mp hp).resolve_left (by positivity)⟩


theorem centre_square_separate (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) : SquareSeparate hd ha :=
  ⟨decode n ∘ ballA D,decode n ∘ ballB D 0 a R,
    lower_trace D (trace_even D (Nat.succ_pos _) ha) (ballA_prescribed D hd ha hr he),
    lower_trace D (right_even D ha) (ballB_prescribed D hd 0 ha hr he),
    fun φ _ hx => square_separate hd ha R φ hx⟩

lemma smooth_boundary_eq (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (φ : Data n) :
    firstSquareTerm hd ha (includeSmooth D φ) = firstTerm D ha φ ∧
      secondSquareTerm hd ha (includeSmooth D φ) = secondTerm D ha φ := by
  unfold firstSquareTerm secondSquareTerm
  rw [smooth_weight_eq]
  exact ⟨rfl,rfl⟩

lemma SquareSeparate.both {hd : 2 ≤ n+1} {ha : a ∈ D.inner} (h : SquareSeparate hd ha) :
    SquareBoth hd ha := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  refine ⟨A,B,hA,hB,?_⟩
  intro φ x hx
  obtain ⟨h₁,h₂⟩ := he φ x hx
  exact ⟨h₁.1.add h₂.1,by rw [lap_add_algebra h₁.1 h₂.1,h₁.2,h₂.2,add_zero]⟩

lemma SquareSeparate.first {hd : 2 ≤ n+1} {ha : a ∈ D.inner} (h : SquareSeparate hd ha) :
    SquareFirst hd ha := by
  obtain ⟨A,B,hA,hB,he⟩ := h
  exact ⟨A,hA,fun φ x hx => (he φ x hx).1⟩

end Para
end Szego.Geometry
