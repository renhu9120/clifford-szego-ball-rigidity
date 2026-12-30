import SzegoDomain.BoundaryKernels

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

open Jump Covariance
variable {s : Side} {p x : Space (n+1)} {r : ℝ} {u : OperatorWall D}

variable {R : Space (n+1) → Cl n}

lemma bar_one (n : ℕ) : barMap n 1 = 1 := by
  rw [barMap_eq]
  apply represent_injective n
  rw [represent_conjugate,map_one,transpose_one]

lemma bar_unit_iff (z : Cl n) : IsUnit (barMap n z) ↔ IsUnit z := by
  have h {u : Cl n} (hu : IsUnit u) : IsUnit (barMap n u) := by
    have he := congrArg (barMap n) (Ring.inverse_mul_cancel _ hu)
    rw [bar_mul,bar_one] at he
    exact (inverse_pair he).1
  exact ⟨fun hu => by simpa only [RightLow.invol] using h hu,h⟩

lemma simultaneous (hx : x ∈ D.boundary) (F : W → Cl n) :
    (IsUnit (switchSide D F x) ↔ IsUnit (F x)) ∧
    (IsUnit (F x) → Ring.inverse (switchSide D F x) =
      normalCl D x * barMap n (Ring.inverse (F x))) := by
  have hn := normalCl_unit hx
  have hm := reverse_inverse hn
  have hh (hu : IsUnit (F x)) : switchSide D F x *
      (normalCl D x * barMap n (Ring.inverse (F x))) = 1 := by
    rw [switchSide,mul_assoc,← mul_assoc (barMap n (normalCl D x)),hm,one_mul,
      ← bar_mul,Ring.inverse_mul_cancel _ hu,bar_one]
  refine ⟨⟨fun hu => ?_,fun hu => (inverse_pair (hh hu)).1⟩,fun hu => (inverse_pair (hh hu)).2⟩
  have he := hu.mul (inverse_pair hn).1
  rw [switchSide,mul_assoc,hm,mul_one,bar_unit_iff] at he
  exact he

theorem kernels_on_wall (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :
    ∃ R : W → Cl n, ContDiffOn ℝ ∞ R (closure D.inner) ∧
      EqOn (garabedianExtension a R) (rightKernel D ha) D.inner ∧
      garabedianExtension a R =ᶠ[ae D.surfaceMeasure] rightBoundary D ha ∧
      ∀ x ∈ D.boundary, garabedianExtension a R x =
        barMap n (closed D ha x) * barMap n (normalCl D x) ∧
      (IsUnit (garabedianExtension a R x) ↔ IsUnit (closed D ha x)) ∧
      (IsUnit (closed D ha x) → Ring.inverse (garabedianExtension a R x) =
        normalCl D x * barMap n (Ring.inverse (closed D ha x))) := by
  obtain ⟨R,hs,he,hr,hv⟩ := pointwise_boundary hd ha
  refine ⟨R,hs,he,hr,fun y hy => ?_⟩
  rw [hv hy]
  exact ⟨rfl,simultaneous hy _⟩


end Para
end Szego.Geometry
