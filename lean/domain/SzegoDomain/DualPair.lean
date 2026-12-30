import SzegoDomain.DualTests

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

lemma weighted_adjoint (D : SmoothDomain d) {u v h k w : OperatorWall D}
    (hv : ∀ᵐ y ∂D.surfaceMeasure, v y = Model.trans d (k y) * h y)
    (hw : ∀ᵐ y ∂D.surfaceMeasure, k y * u y = w y) :
    ⟪toHilbert D u,toHilbert D v⟫ = ⟪toHilbert D w,toHilbert D h⟫ := by
  rw [surface_inner,surface_inner]
  apply integral_congr_ae
  filter_upwards [hv,hw] with y hy hz
  rw [hy,← hz,transpose_mul,mul_assoc]

theorem annihilate_cross (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} {ha : a ∈ D.inner} (ho : Unweighted D ha)
    (h k : OperatorWall D) (hh : h ∈ traceSpace D (coords (n+1)))
    (he : ∀ᵐ y ∂D.surfaceMeasure, h y ∈ evenAlg (n+1))
    (hk : k ∈ traceSpace D (coords (n+1))) {v w : OperatorWall D}
    (hv : ∀ᵐ y ∂D.surfaceMeasure, v y = Model.trans (n+1) ((szegoTrace D ha).val y) * h y)
    (hw : ∀ᵐ y ∂D.surfaceMeasure, w y = Model.trans (n+1) ((szegoTrace D ha).val y) *
      (normalAction D k y)) :
    ⟪toHilbert D v,toHilbert D w⟫ = 0 := by
  have ev : ∀ᵐ y ∂D.surfaceMeasure, v y ∈ evenAlg (n+1) := by
    filter_upwards [hv,he,trace_even D (Nat.succ_pos n) ha] with y hy hz ht
    rw [hy]
    exact (evenAlg _).mul_mem (even_transpose ht) hz
  apply dual_orthogonal (dense_input D ev)
  intro φ
  obtain ⟨u,h0,hu⟩ := unweighted_test D hd ho φ
  refine ⟨toHilbert D u,h0,?_,?_⟩
  · have hφ : ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y * inputLp D φ y =
        weightLp D ha φ y := by
      filter_upwards [inputLp_ae D φ,weighted_ae D (szegoTrace D ha).val (asData φ)] with y hy hz
      exact (congrArg ((szegoTrace D ha).val y * ·) hy).trans hz.symm
    have eq := szego_orthogonal D (weightLp D ha φ) hh
    rw [← surface_inner,map_sub,inner_sub_right] at eq
    exact (weighted_adjoint D hv hu).trans ((real_inner_comm _ _).trans
      (((sub_eq_zero.mp eq).symm.trans (real_inner_comm _ _)).trans
        (weighted_adjoint D hv hφ).symm))
  · rw [weighted_adjoint D hw hu]
    exact normal_orthogonal D (szego_mem D _) hk

theorem matrix_cross (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} {ha : a ∈ D.inner} (ho : Unweighted D ha)
    (h k : OperatorWall D) (hh : h ∈ traceSpace D (coords (n+1)))
    (he : ∀ᵐ y ∂D.surfaceMeasure, h y ∈ evenAlg (n+1))
    (hk : k ∈ traceSpace D (coords (n+1))) {v w : OperatorWall D}
    (hv : ∀ᵐ y ∂D.surfaceMeasure, v y = Model.trans (n+1) ((szegoTrace D ha).val y) * h y)
    (hw : ∀ᵐ y ∂D.surfaceMeasure, w y = Model.trans (n+1) ((szegoTrace D ha).val y) *
      (normalAction D k y)) :
    (∫ y, Model.trans (n+1) (v y) * w y ∂D.surfaceMeasure) = 0 := by
  let c := ∫ y, Model.trans (n+1) (v y) * w y ∂D.surfaceMeasure
  let b := Model.trans (n+1) c
  have hw' : ∀ᵐ y ∂D.surfaceMeasure, rightAction D b w y =
      Model.trans (n+1) ((szegoTrace D ha).val y) * normalAction D (rightAction D b k) y := by
    filter_upwards [hw,action_ae D b w,action_ae D b (normalAction D k)] with y hy hz ht
    rw [normal_action_commutes,hz,ht,hy,mul_assoc]
  have h0 := annihilate_cross D hd ho h (rightAction D b k) hh he
    (right_invariant _ _ hk) hv hw'
  rw [surface_inner] at h0
  let L := (Model.tr (n+1)).comp ((ContinuousLinearMap.mul ℝ (Ops (n+1))).flip b)
  have hz : L c = 0 := by
    unfold c
    rw [← L.integral_comp_comm (inner_integrable D v w)]
    refine Eq.trans (integral_congr_ae ?_) h0
    filter_upwards [action_ae D b w] with y hy
    rw [hy,← mul_assoc]
    rfl
  apply (axes_pairing (n+1)).definite c
  exact (trace_cycle _ _).trans hz

end Para
end Szego.Geometry
