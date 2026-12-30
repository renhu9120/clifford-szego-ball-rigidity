import SzegoDomain.LocalIdentity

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
open KS

lemma boundary_matrix_units (D : SmoothDomain (n+1)) {a : W} {ha : a ∈ D.inner}
    (hu : boundaryUnits D ha) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) := by
  filter_upwards [hu,trace_even D (Nat.succ_pos _) ha] with y hy he
  have h := (encode_unit_iff _).mpr hy
  rwa [leftBoundary,Function.comp_apply,encode_of_mem he] at h

lemma scalar_test_l2 (D : SmoothDomain (n+1)) {a : W} {ha : a ∈ D.inner}
    (hu : boundaryUnits D ha) (ht : ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure)
    (φ : SmoothData (n+1)) (he : evenDatum D φ) :
    MemLp (firstBoundaryTerm D ha (weighted D (szegoTrace D ha).val φ)) 2 D.surfaceMeasure := by
  refine MemLp.ae_eq ?_ ((encode n).comp_memLp' (ht (fromData φ)))
  filter_upwards [hu,encode_terms D ha (fromData φ)] with y hy h
  rw [← data_same D _ he]
  exact (h hy).2.1

theorem matrix_test_l2 (D : SmoothDomain (n+1)) {a : W} {ha : a ∈ D.inner}
    (hu : boundaryUnits D ha) (ht : ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure)
    (φ : SmoothData (n+1)) :
    MemLp (firstBoundaryTerm D ha (weighted D (szegoTrace D ha).val φ)) 2 D.surfaceMeasure := by
  let e := Module.finBasis ℝ (Ops (n+1))
  let l := fun j => (e.coord j).toContinuousLinearMap
  have hr (z : Ops (n+1)) : ∑ j, l j z • e j = z := e.sum_repr z
  let v := fun j => weighted D (szegoTrace D ha).val (scalarCoordinate φ (l j))
  have hi (j) : MemLp (firstBoundaryTerm D ha (v j)) 2 D.surfaceMeasure :=
    scalar_test_l2 D hu ht _ (scalar_even D _ _)
  have hsum := memLp_finsetSum Finset.univ fun j _ => (hi j).mul_const (e j)
  apply MemLp.ae_eq _ hsum
  let w := fun j => rightAction D (e j) (szegoProjection D (v j))
  have he : szegoProjection D (weighted D (szegoTrace D ha).val φ) = ∑ j, w j := by
    rw [decompose_weighted D _ φ e l hr,map_sum]
    exact Finset.sum_congr rfl fun j _ => project_right_action D _ _
  filter_upwards [Lp.coeFn_finsetSum Finset.univ w,
    ae_all_iff.mpr (fun j => action_ae D (e j) (szegoProjection D (v j)))] with y hs hy
  unfold firstBoundaryTerm
  rw [he,hs,Finset.sum_apply,Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro j _
  rw [show w j y = _ from hy j,mul_assoc]

lemma inverse_meas (D : SmoothDomain d) (k : OperatorWall D)
    (hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y)) :
    AEStronglyMeasurable (fun y => Ring.inverse (k y)) D.surfaceMeasure := by
  classical
  letI : MeasurableSpace (Ops d) := borel (Ops d)
  letI : BorelSpace (Ops d) := ⟨rfl⟩
  let S : Set (Ops d) := {u | IsUnit u}
  have hc : ContinuousOn Ring.inverse S := by
    intro x hx
    have hu : IsUnit x := hx
    have hI := contDiffAt_ringInverse ℝ (n := 1) hu.unit
    rw [hu.unit_spec] at hI
    exact hI.continuousAt.continuousWithinAt
  have h := hc.measurable_piecewise (g := fun _ => 0) continuousOn_const Units.isOpen.measurableSet
  refine (h.comp (Lp.stronglyMeasurable k).measurable).stronglyMeasurable.aestronglyMeasurable.congr ?_
  filter_upwards [hk] with y hy
  exact piecewise_eq_of_mem S Ring.inverse _ (show k y ∈ S from hy)

lemma near_identity {A : Type*} [NormedRing A] (G P : A) (hp : ‖P-1‖ ≤ 1/2) :
    ‖G‖ ≤ 2 * ‖G * P‖ := by
  have h := norm_sub_le (G * P) (G * (P-1))
  have h1 := (norm_mul_le G (P-1)).trans (mul_le_mul_of_nonneg_left hp (norm_nonneg _))
  rw [mul_sub,mul_one,sub_sub_cancel] at h
  rw [mul_sub,mul_one] at h1
  linarith

end Para
end Szego.Geometry
