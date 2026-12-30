import SzegoDomain.RightProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def paravector (j : Fin d) (v : V) := gamma j * coords d v

lemma paravector_even (j : Fin d) (v : V) : paravector j v ∈ evenAlg d := by
  rw [paravector,← coords_axis j]
  exact even_product _ _

def conjugateNormal (D : SmoothDomain d) (j : Fin d) (y : V) :=
  Model.trans d (paravector j (D.normal y))

lemma normal_parity (D : SmoothDomain d) (j : Fin d) (y : V) :
    conjugateNormal D j y = normalMatrix D y * gamma j := by
  rw [conjugateNormal,paravector,transpose_mul,transpose_coord,transpose_gamma]
  rfl

/-- The boundary transform J in the positive representation. -/
def boundaryTurn (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) :=
  turn D j (rightAction D (gamma j) (normalAction D u))

lemma boundaryTurn_ae (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) :
    (boundaryTurn D j u : V → Ops d) =ᶠ[ae D.surfaceMeasure]
      fun y => Model.trans d (u y) * conjugateNormal D j y := by
  filter_upwards [turn_ae D j (rightAction D (gamma j) (normalAction D u)),
    action_ae D (gamma j) (normalAction D u),normal_ae D u] with y h1 h2 h3
  refine h1.trans ?_
  rw [Function.comp_apply,h2,h3,rotate_apply,transpose_mul,transpose_mul,transpose_gamma,
    normal_parity,normalMatrix,transpose_coord,← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul,
    mul_assoc]

def rightBoundaryKernel (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) :=
  boundaryTurn D j (szegoTrace D ha).val

lemma rightInput_ae (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    (φ : SmoothData d) :
    (boundaryTurn D j (weighted D (szegoTrace D ha).val φ) : V → Ops d) =ᶠ[ae D.surfaceMeasure]
      fun y => Model.trans d (φ.val y) * rightBoundaryKernel D j ha y := by
  filter_upwards [boundaryTurn_ae D j (weighted D (szegoTrace D ha).val φ),
    weighted_ae D (szegoTrace D ha).val φ,boundaryTurn_ae D j (szegoTrace D ha).val]
    with y h1 h2 h3
  unfold rightBoundaryKernel
  rw [h1,h2,h3,transpose_mul,mul_assoc]

def rightNumerator (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    (φ : SmoothData d) :=
  rightField D j (rightProjection D j (boundaryTurn D j (weighted D (szegoTrace D ha).val φ)))

lemma right_factor (D : SmoothDomain d) {x : V} (hx : x ∈ D.inner)
    (u : OperatorWall D) (c : Ops d) :
    hardyField D (coords d) (projected D (rightAction D c u)) x =
      hardyField D (coords d) (projected D u) x * c := by
  rw [projected_value D hx,projected_value D hx,
    ← mul_int (inner_integrable D (szegoTrace D hx).val u)]
  apply integral_congr_ae
  filter_upwards [action_ae D c u] with y hy
  rw [hy,mul_assoc]

theorem right_numerator_conversion (D : SmoothDomain d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) (φ : SmoothData d) {x : V} (hx : x ∈ D.inner) :
    Model.trans d (rightNumerator D j ha φ x) = gamma j * secondNumerator D ha φ x := by
  let u := weighted D (szegoTrace D ha).val φ
  have h : rightNumerator D j ha φ x =
      rotate j (hardyField D (coords d) (projected D (rightAction D (gamma j) (normalAction D u))) x) := by
    unfold rightNumerator rightField rightProjection boundaryTurn
    rw [turn_twice,turn_twice]
    rfl
  rw [h,right_factor D hx,rotate_apply,transpose_mul,transpose_mul,transpose_gamma,
    transpose_twice,mul_assoc _ (gamma j) (gamma j),gamma_sq,mul_one]
  rfl

theorem summand_order (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    (φ : SmoothData d) (B : V → Ops d) {x : V} (hx : x ∈ D.inner) :
    Model.trans d (rightNumerator D j ha φ x * B x) =
      (Model.trans d (B x) * gamma j) * secondNumerator D ha φ x := by
  rw [transpose_mul,right_numerator_conversion D j ha φ hx,mul_assoc]

end Szego.Geometry
