import SzegoDomain.ConeSupremum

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

open NT

def HardyProjection (side : Side) (D : SmoothDomain (n+1)) (r : ℝ)
    (φ ψ F : W → Cl n) : Prop :=
  MemLp φ 2 D.surfaceMeasure ∧ MemLp ψ 2 D.surfaceMeasure ∧ HardyTrace side D r F ψ ∧
    ∀ g G, MemLp g 2 D.surfaceMeasure → HardyTrace side D r G g →
      (∫ y, coefficientPair (g y) (φ y - ψ y) ∂D.surfaceMeasure) = 0

lemma HardyTrace.to_pair {r : ℝ} {side : Side} {F φ : W → Cl n}
    (h : HardyTrace side D r F φ) (hr : 1 < r) : CliffordPair side D F φ :=
  ⟨h.1,r,hr,maximal_iff.mp h.2.1,h.2.2⟩

theorem projection_realized (side : Side) (hd : 2 ≤ n+1) {r : ℝ} (hr : 1 < r)
    {φ : W → Cl n} {u : OperatorWall D} (he : encode n ∘ φ =ᶠ[ae D.surfaceMeasure] u) :
    HardyProjection side D r φ (decode n ∘ sideProjection side D u)
      (recoverField side D (sideProjection side D u)) := by
  obtain ⟨hm,hg,ho⟩ := projected_nt side he
  have hu : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1) := by
    filter_upwards [he] with y hy
    rw [← hy];exact represent_even (φ y)
  have hv : ∀ᵐ y ∂D.surfaceMeasure, sideProjection side D u y ∈ evenAlg (n+1) := by
    cases side with
    | left => exact projected_even D (Nat.succ_pos _) (f := u) hu
    | right => exact right_projected_even D 0 (u := u) hu
  have he' : encode n ∘ (decode n ∘ sideProjection side D u) =ᶠ[ae D.surfaceMeasure]
      sideProjection side D u := hv.mono fun _ h => encode_of_mem (n := n) h
  exact ⟨mem_of_rep D he,hm,hardy_trace_all hd he' hg hr,fun g G h hp =>
    ho g ⟨h,G,hp.to_pair hr⟩ hd⟩

theorem nt_numerators (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {r : ℝ} (hr : 1 < r)
    (φ : SquareData D) :
    HardyProjection .left D r (fun y => leftBoundary D ha y * φ.val y)
      (decode n ∘ szegoProjection D (squareWeight hd ha φ)) (leftSquare hd ha φ) ∧
    HardyProjection .right D r (fun y => conjugate (φ.val y) * rightBoundary D ha y)
      (decode n ∘ rightProjection D 0 (boundaryTurn D 0 (squareWeight hd ha φ))) (rightSquare hd ha φ) := by
  have he : encode n ∘ (fun y => leftBoundary D ha y * φ.val y) =ᶠ[ae D.surfaceMeasure]
      squareWeight hd ha φ := by
    filter_upwards [squareWeight_ae hd ha φ,trace_even D (Nat.succ_pos _) ha] with y hy hk
    rw [Function.comp_apply,encode_mul,leftBoundary,Function.comp_apply,encode_of_mem hk,hy]
  have he' : encode n ∘ (fun y => conjugate (φ.val y) * rightBoundary D ha y) =ᶠ[ae D.surfaceMeasure]
      boundaryTurn D 0 (squareWeight hd ha φ) := by
    filter_upwards [squareWeight_ae hd ha φ,boundaryTurn_ae D 0 (squareWeight hd ha φ),
      right_even D ha,boundaryTurn_ae D 0 (szegoTrace D ha).val] with y hy ht hk hu
    rw [Function.comp_apply,encode_mul,encode_bar,rightBoundary,Function.comp_apply,
      encode_of_mem hk,rightBoundaryKernel,hu,ht,hy,transpose_mul,mul_assoc]
  exact ⟨projection_realized .left hd hr he,projection_realized .right hd hr he'⟩

theorem nt_kernel (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {r : ℝ} (hr : 1 < r) :
    HardyProjection .left D r (decode n ∘ cauchyDatum D a) (leftBoundary D ha) (kernel D ha) := by
  have he : encode n ∘ (decode n ∘ cauchyDatum D a) =ᶠ[ae D.surfaceMeasure] datumLp D ha := by
    filter_upwards [(datum_l2 D ha).coeFn_toLp,D.ae_mem_boundary] with y hy hw
    have h : cauchyDatum D a y ∈ evenAlg (n+1) := by
      rw [cauchyDatum,normalWeight,cauchy,smul_mul_assoc,mul_smul_comm]
      exact (evenAlg _).smul_mem ((evenAlg _).smul_mem (even_product _ _) _) _
    exact (encode_of_mem h).trans hy.symm
  exact projection_realized .left hd hr he

end Para
end Szego.Geometry
