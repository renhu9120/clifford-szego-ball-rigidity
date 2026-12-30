import SzegoDomain.AffineTransfer

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


variable {ha : a ∈ D.inner}

def HarmonicSum (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (A B : W → Cl n) : Prop :=
  ∀ φ : Data n, ∀ x ∈ D.inner, solvesLaplace
    (fun y => A y * leftInput D ha φ y + conjugate (rightInput D ha φ y * B y)) x

lemma matrix_split (hu : boundaryUnits D ha) (ht : HarmonicSum D ha A B) :
    Multiplies D (encode n ∘ A) ∧ Multiplies D (multiplierRight n ∘ B) := by
  have hi : ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) := by
    filter_upwards [trace_even D (Nat.succ_pos n) ha,hu] with y hy hz
    have hh := (encode_unit_iff _).mpr hz
    rwa [leftBoundary,Function.comp_apply,encode_of_mem hy] at hh
  have dense := pair_dense D ha hi
  let U := encode n ∘ A
  let C := multiplierRight n ∘ B
  have hscalar (φ : SmoothData (n+1)) (x : W) (hx : x ∈ D.inner) :
      solvesLaplace (combined D ha U C φ) x := by
    apply scalar_at D ha U C x hx _ φ
    intro ψ hψ
    let p := scalarInput (n+1) ψ hψ
    have hp : evenDatum D p := scalar_even D ψ hψ
    refine (solves_transfer ?_).mp (ht (fromData p) x hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    change encode n (A y * leftInput D ha (fromData p) y +
      conjugate (rightInput D ha (fromData p) y * B y)) = combined D ha U C p y
    rw [map_add,encode_mul,encode_bar,encode_mul,lift_left D ha hp hy,lift_right D ha hp hy,
      transpose_mul,right_numerator_conversion D 0 ha p hy,← mul_assoc _ (gamma 0)]
    rfl
  let T := hardyExtension D (Nat.succ_pos n) (axes_frame _)
  have h0 : ∃ h, T.ext h = fun _ => 0 := hardy_zero D (coords (n+1))
  obtain ⟨t,ht'⟩ := hardy_unit D (Nat.succ_pos n) (axes_frame _)
  have sep (x) (hx : x ∈ D.inner) :=
    separate_harmonic_sum T T (U := U) («V» := C) dense hx h0
      ⟨t,ht' hx⟩ h0 ⟨t,by rw [show T.ext t x = 1 from ht' hx];exact isUnit_one⟩
      (fun j => hscalar j x hx)
  exact ⟨fun x hx => ⟨(sep x hx).1.1,(sep x hx).2.1⟩,
    fun x hx => ⟨(sep x hx).1.2,(sep x hx).2.2⟩⟩

theorem split_sum (hn : 0 < n) (hu : boundaryUnits D ha) (ht : HarmonicSum D ha A B) :
    ContDiffOn ℝ ∞ A D.inner ∧ ContDiffOn ℝ ∞ B D.inner ∧
      LeftProducts D A ∧ RightProducts D B := by
  obtain ⟨h₁,h₂⟩ := matrix_split hu ht
  have h₃ := left_products hn h₁
  have h₄ := right_products hn h₂
  exact ⟨fun _ hx => (h₃.system.smooth hn hx).contDiffWithinAt,
    fun _ hx => (((right_criterion hn).mp h₄).smooth hn hx).contDiffWithinAt,h₃,h₄⟩

theorem split_first (hn : 0 < n) (hu : boundaryUnits D ha)
    (ht : ∀ φ : Data n, ∀ x ∈ D.inner,
      solvesLaplace (fun y => A y * leftInput D ha φ y) x) :
    ContDiffOn ℝ ∞ A D.inner ∧ LeftProducts D A := by
  have hs : HarmonicSum D ha A (fun _ => 0) := by
    intro φ x hx
    simp only [mul_zero,← barMap_eq,map_zero,add_zero]
    exact ht φ _ hx
  obtain ⟨h₁,_,h₂,_⟩ := split_sum hn hu hs
  exact ⟨h₁,h₂⟩


end Szego.Geometry.Para.Affine
