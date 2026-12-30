import SzegoDomain.RightPole

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma normal_conjugate_cancel (D : SmoothDomain d) (j : Fin d) {y : V} (hy : y ∈ D.boundary) :
    conjugateNormal D j y * paravector j (D.normal y) = 1 := by
  rw [normal_parity,paravector,normalMatrix,mul_assoc,← mul_assoc (gamma j) (gamma j),
    gamma_sq,one_mul,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,one_pow,one_smul]

lemma right_inverse_trace (D : SmoothDomain d) (j : Fin d) {y : V} (hy : y ∈ D.boundary)
    {k : Ops d} (hk : IsUnit k) :
    IsUnit (Model.trans d k * conjugateNormal D j y) ∧
    Ring.inverse (Model.trans d k * conjugateNormal D j y) =
      paravector j (D.normal y) * Model.trans d (Ring.inverse k) := by
  apply inverse_pair
  rw [mul_assoc,← mul_assoc (conjugateNormal D j y),normal_conjugate_cancel D j hy,one_mul,
    ← transpose_mul,Ring.inverse_mul_cancel _ hk,transpose_one]

lemma division_identity (D : SmoothDomain d) (j : Fin d) {y : V} (hy : y ∈ D.boundary)
    {k : Ops d} (hk : IsUnit k) (u : Ops d) :
    Model.trans d ((Model.trans d u * conjugateNormal D j y) *
      Ring.inverse (Model.trans d k * conjugateNormal D j y)) = Ring.inverse k * u := by
  rw [(right_inverse_trace D j hy hk).2,mul_assoc,← mul_assoc (conjugateNormal D j y),
    normal_conjugate_cancel D j hy,one_mul,← transpose_mul,transpose_twice]

def firstBoundaryTerm (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (v : OperatorWall D) (y : V) :=
  Ring.inverse ((szegoTrace D ha).val y) * szegoProjection D v y

def secondBoundaryTerm (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    (v : OperatorWall D) (y : V) :=
  Model.trans d (rightProjection D j (boundaryTurn D j v) y *
    Ring.inverse (rightBoundaryKernel D j ha y))

theorem second_boundary_formula (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) (v : OperatorWall D) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) →
      secondBoundaryTerm D j ha v y =
        Ring.inverse ((szegoTrace D ha).val y) * (v y - szegoProjection D v y) := by
  filter_upwards [D.ae_mem_boundary,boundaryTurn_ae D j (v-szegoProjection D v),
    boundaryTurn_ae D j (szegoTrace D ha).val,Lp.coeFn_sub v (szegoProjection D v)]
    with y hy hv hk hs
  intro hu
  rw [secondBoundaryTerm,boundary_intertwining D hd,hv,hs,Pi.sub_apply,rightBoundaryKernel,hk]
  exact division_identity D j hy hu _

/-- Pointwise boundary decomposition on the invertibility set. No L²
claim about the divided summands is made in this theorem. -/
theorem boundary_division (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) {φ : V → Ops d} {v : OperatorWall D}
    (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => (szegoTrace D ha).val y * φ y) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) →
      firstBoundaryTerm D ha v y + secondBoundaryTerm D j ha v y = φ y := by
  filter_upwards [hv,second_boundary_formula D hd j ha v] with y hy hg
  intro hu
  rw [hg hu,firstBoundaryTerm,← mul_add,add_sub_cancel,hy,← mul_assoc,
    Ring.inverse_mul_cancel _ hu,one_mul]

theorem smooth_division (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) (φ : SmoothData d) :
    ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y) →
      firstBoundaryTerm D ha (weighted D (szegoTrace D ha).val φ) y +
      secondBoundaryTerm D j ha (weighted D (szegoTrace D ha).val φ) y = φ.val y :=
  boundary_division D hd j ha (weighted_ae D _ φ)

end Szego.Geometry
