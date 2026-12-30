import SzegoDomain.OrthogonalSum

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma action_adjoint (D : SmoothDomain d) (c : Ops d) (u v : OperatorWall D) :
    ⟪toHilbert D (rightAction D c u),toHilbert D v⟫ =
      ⟪toHilbert D u,toHilbert D (rightAction D (Model.trans d c) v)⟫ := by
  rw [surface_inner,surface_inner]
  apply integral_congr_ae
  filter_upwards [action_ae D c u,action_ae D (Model.trans d c) v] with y hy hz
  rw [hy,hz,transpose_mul,mul_assoc,trace_cycle,mul_assoc]

theorem project_right_action (D : SmoothDomain d) (c : Ops d) (f : OperatorWall D) :
    szegoProjection D (rightAction D c f) = rightAction D c (szegoProjection D f) := by
  let p := szegoProjection D f
  have hp := right_invariant D c (szego_mem D f)
  have he : (hilbertTraces D).starProjection (toHilbert D (rightAction D c f)) =
      toHilbert D (rightAction D c p) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hilbert_mem D hp)
    intro w hw
    rw [← map_sub,← map_sub,← hilbert_right D w,action_adjoint,real_inner_comm]
    rw [surface_inner]
    exact szego_orthogonal D f (right_invariant D (Model.trans d c) hw)
  change fromHilbert D ((hilbertTraces D).starProjection (toHilbert D (rightAction D c f))) = _
  rw [he,hilbert_left]

theorem boundary_intertwining (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    (f : OperatorWall D) :
    rightProjection D j (boundaryTurn D j f) = boundaryTurn D j (f - szegoProjection D f) := by
  have e : f - szegoProjection D f = normalAction D (szegoProjection D (normalAction D f)) := by
    exact sub_eq_iff_eq_add'.mpr (orthogonal_sum D hd f).symm
  rw [rightProjection,boundaryTurn,turn_twice,project_right_action,e,boundaryTurn,normal_twice]

theorem boundary_split (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d) (f : OperatorWall D) :
    boundaryTurn D j (szegoProjection D f) =
      boundaryTurn D j f - rightProjection D j (boundaryTurn D j f) := by
  rw [boundary_intertwining D hd]
  unfold boundaryTurn
  rw [map_sub,map_sub,map_sub,sub_sub_cancel]

def fundamental (d : ℕ) (j : Fin d) (a y : Space d) :=
  (sphereArea d)⁻¹ • (cauchy (coords d) d a y * gamma j)

def fundamentalLp (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) :=
  boundaryTurn D j (datumLp D ha)

theorem fundamental_ae (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) :
    (fundamentalLp D j ha : V → Ops d) =ᶠ[ae D.surfaceMeasure] fundamental d j a := by
  filter_upwards [boundaryTurn_ae D j (datumLp D ha),(datum_l2 D ha).coeFn_toLp,
    D.ae_mem_boundary] with y ht he hy
  refine ht.trans ?_
  rw [show datumLp D ha y = _ from he,cauchyDatum,normalWeight,cauchy,transpose_mul,
    map_smul,map_smul,transpose_coord,transpose_coord,normal_parity,normalMatrix,
    smul_mul_assoc,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_assoc,
    ← mul_assoc (coords d (D.normal y)),cliff_sq (axes_frame d),
    D.norm_normal_of_mem_boundary hy,one_pow,one_smul,one_mul,fundamental,cauchy,
    smul_mul_assoc,smul_comm]

def regularRightTrace (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) :=
  rightProjection D j (fundamentalLp D j ha)

def garabedian (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) (x : V) :=
  fundamental d j a x - rightField D j (regularRightTrace D j ha) x

theorem garabedian_trace (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) :
    (fun y => fundamental d j a y - regularRightTrace D j ha y) =ᶠ[ae D.surfaceMeasure]
      fun y => Model.trans d ((szegoTrace D ha).val y) * conjugateNormal D j y := by
  have he : rightBoundaryKernel D j ha = fundamentalLp D j ha - regularRightTrace D j ha :=
    boundary_split D hd j (datumLp D ha)
  have e : (rightBoundaryKernel D j ha : V → Ops d) =ᶠ[ae D.surfaceMeasure]
      fun y => Model.trans d ((szegoTrace D ha).val y) * conjugateNormal D j y :=
    boundaryTurn_ae D j _
  rw [he] at e
  refine EventuallyEq.trans ?_ e
  filter_upwards [fundamental_ae D j ha,Lp.coeFn_sub (fundamentalLp D j ha)
    (regularRightTrace D j ha)] with y hy hz
  rw [hz,Pi.sub_apply,hy]

end Szego.Geometry
