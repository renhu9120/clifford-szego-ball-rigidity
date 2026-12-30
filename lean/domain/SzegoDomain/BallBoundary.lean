import SzegoDomain.BoundaryDivision

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma centre_class (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    ∃ c : ℝ, 0 < c ∧
      (∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y = c • (1 : Ops d)) ∧
      ∀ x ∈ D.inner, szegoKernel D ha x = c • (1 : Ops d) := by
  have h := projected_centre D hd ha hr he
  have hσ := sphereArea_pos (by omega : 0 < d)
  exact ⟨R * (R^d)⁻¹ / sphereArea d,by positivity,h.trace,fun _ hx => h.interior (by omega) hx⟩

lemma scalar_unit {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {c : ℝ} (hc : c ≠ 0) :
    IsUnit (c • (1 : A)) := by
  rw [← Algebra.algebraMap_eq_smul_one]
  exact (isUnit_iff_ne_zero.mpr hc).map _

theorem projection_orthogonal (D : SmoothDomain d) (u : OperatorWall D) :
    ⟪toHilbert D (szegoProjection D u),toHilbert D (u - szegoProjection D u)⟫ = 0 := by
  rw [surface_inner]
  exact szego_orthogonal D u (szego_mem D u)

lemma centre_term_values (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R)
    (u v : OperatorWall D)
    (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => (szegoTrace D ha).val y * u y) :
    firstBoundaryTerm D ha v =ᶠ[ae D.surfaceMeasure] (szegoProjection D u : V → Ops d) ∧
    secondBoundaryTerm D j ha v =ᶠ[ae D.surfaceMeasure] (u - szegoProjection D u : OperatorWall D) := by
  obtain ⟨c,hc,hk,_⟩ := centre_class D hd ha hr he
  have eq : v = rightAction D (c • 1) u := by
    apply Lp.ext
    filter_upwards [hv,hk,action_ae D (c • 1) u] with y hy hz hs
    rw [hy,hz,smul_mul_assoc,one_mul,hs,mul_smul_comm,mul_one]
  have hp : szegoProjection D v = rightAction D (c • 1) (szegoProjection D u) := by rw [eq,project_right_action]
  have h1 : firstBoundaryTerm D ha v =ᶠ[ae D.surfaceMeasure] (szegoProjection D u : V → Ops d) := by
    filter_upwards [hk,action_ae D (c • 1) (szegoProjection D u)] with y hy hs
    rw [firstBoundaryTerm,hp,hy,hs,mul_smul_comm,mul_one]
    have hu : IsUnit (c • (1 : Ops d)) := scalar_unit hc.ne'
    rw [show c • szegoProjection D u y = (c • (1 : Ops d)) * szegoProjection D u y by
      rw [smul_mul_assoc,one_mul],← mul_assoc,Ring.inverse_mul_cancel _ hu,one_mul]
  refine ⟨h1,?_⟩
  filter_upwards [h1,hk,boundary_division D hd j ha (φ := u) hv,
    Lp.coeFn_sub u (szegoProjection D u)] with y h1' hk' h2 hs
  have hh := h2 (by rw [hk'];exact scalar_unit hc.ne')
  rw [h1'] at hh
  rw [hs,Pi.sub_apply]
  exact eq_sub_of_add_eq' hh

/-- Both terms are the unweighted complementary projections for every
L² datum at the centre. -/
theorem centre_all_data (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R)
    (u : OperatorWall D) :
    ∃ v : OperatorWall D, ((v : V → Ops d) =ᶠ[ae D.surfaceMeasure]
        fun y => (szegoTrace D ha).val y * u y) ∧
      (firstBoundaryTerm D ha v =ᶠ[ae D.surfaceMeasure] (szegoProjection D u : V → Ops d)) ∧
      (secondBoundaryTerm D j ha v =ᶠ[ae D.surfaceMeasure]
        (u - szegoProjection D u : OperatorWall D)) ∧
      ⟪toHilbert D (szegoProjection D u),toHilbert D (u - szegoProjection D u)⟫ = 0 := by
  obtain ⟨c,_,hk,_⟩ := centre_class D hd ha hr he
  have hv : (rightAction D (c • 1) u : OperatorWall D) =ᶠ[ae D.surfaceMeasure]
      fun y => (szegoTrace D ha).val y * u y := by
    filter_upwards [hk,action_ae D (c • 1) u] with y hy hs
    rw [hy,hs,mul_smul_comm,mul_one,smul_mul_assoc,one_mul]
  obtain ⟨h1,h2⟩ := centre_term_values D hd j ha hr he u _ hv
  exact ⟨_,hv,h1,h2,projection_orthogonal D u⟩

end Szego.Geometry
