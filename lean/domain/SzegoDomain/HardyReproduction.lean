import SzegoDomain.Centre

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def rightAction (D : SmoothDomain d) (c : Ops d) : OperatorWall D →L[ℝ] OperatorWall D :=
  ((ContinuousLinearMap.mul ℝ (Ops d)).flip c).compLpL 2 D.surfaceMeasure

lemma action_ae (D : SmoothDomain d) (c : Ops d) (h : OperatorWall D) :
    (rightAction D c h : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => h y * c :=
  ((ContinuousLinearMap.mul ℝ (Ops d)).flip c).coeFn_compLpL h

theorem right_invariant (D : SmoothDomain d) (c : Ops d) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) : rightAction D c h ∈ traceSpace D (coords d) := by
  let H := traceSpace D (coords d)
  let S := regularTraces D (coords d)
  let T := H.comap (rightAction D c).toLinearMap
  have ht : IsClosed (T : Set (OperatorWall D)) :=
    (closed_traceSpace D (coords d)).preimage (rightAction D c).continuous
  have hsub : Submodule.span ℝ S ≤ T := by
    apply Submodule.span_le.mpr
    rintro u ⟨g,hg,hl,he⟩
    change rightAction D c u ∈ (Submodule.span ℝ S).topologicalClosure
    apply (Submodule.span ℝ S).le_topologicalClosure
    apply Submodule.subset_span
    refine ⟨fun y => g y * c,fun y hy => (hg y hy).mul contDiffAt_const,?_,?_⟩
    · intro x hx
      have e (v : V) : pd v (fun y => g y * c) x = pd v g x * c := by
        rw [pd_mul ((hg x (subset_closure hx)).differentiableAt (by simp)) (differentiableAt_const _)]
        simp [pd]
      simp only [leftD,e,← mul_assoc,← Finset.sum_mul]
      exact (congrArg (· * c) (hl x hx)).trans (zero_mul c)
    · filter_upwards [action_ae D c u,he] with y hy hy'
      rw [hy,hy']
  exact (Submodule.span ℝ S).topologicalClosure_minimal hsub ht hh

lemma inner_integrable (D : SmoothDomain d) (g h : OperatorWall D) :
    Integrable (fun y => trans d (g y) * h y) D.surfaceMeasure := by
  have ht : MemLp (fun y => trans d (g y)) 2 D.surfaceMeasure :=
    (trans d).comp_memLp g
  exact ht.integrable_mul (Lp.memLp h)

theorem projected_pairing (D : SmoothDomain d) (f : OperatorWall D)
    {h : OperatorWall D} (hh : h ∈ traceSpace D (coords d)) :
    (∫ y, trans d (f y) * h y ∂D.surfaceMeasure) =
      ∫ y, trans d (szegoProjection D f y) * h y ∂D.surfaceMeasure := by
  let u := f - szegoProjection D f
  let c := ∫ y, trans d (h y) * u y ∂D.surfaceMeasure
  have hc : c = 0 := by
    let L := (Model.tr d).comp (ContinuousLinearMap.mul ℝ (Ops d) (trans d c))
    apply (axes_pairing d).definite c
    change L c = 0
    unfold c
    rw [← L.integral_comp_comm (inner_integrable D h u)]
    refine Eq.trans (integral_congr_ae ?_) (szego_orthogonal D f (right_invariant D c hh))
    filter_upwards [action_ae D c h] with y hy
    rw [hy,transpose_mul,mul_assoc]
    rfl
  apply sub_eq_zero.mp
  rw [← integral_sub (inner_integrable D _ _) (inner_integrable D _ _)]
  have hz : trans d c = 0 := by rw [hc,map_zero]
  refine Eq.trans ?_ hz
  unfold c
  rw [← (trans d).integral_comp_comm (inner_integrable D h u)]
  apply integral_congr_ae
  filter_upwards [Lp.coeFn_sub f (szegoProjection D f)] with y hy
  rw [transpose_mul,transpose_twice,show u y = _ from hy,Pi.sub_apply,map_sub,sub_mul]

theorem hardy_reproducing (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (h : traceSpace D (coords d)) :
    (∫ y, trans d ((szegoTrace D ha).val y) * h.val y ∂D.surfaceMeasure) =
      hardyField D (coords d) h a := by
  refine (projected_pairing D (datumLp D ha) h.property).symm.trans ?_
  apply integral_congr_ae
  filter_upwards [(datum_l2 D ha).coeFn_toLp] with y hy
  have hr (u : V) : trans d (coords d u) = coords d u := rev_position (axes_pairing d) u
  rw [show datumLp D ha y = _ from hy,cauchyDatum,transpose_mul,normalWeight,
    cauchy,map_smul,map_smul,hr,hr,mul_assoc]

theorem szego_diagonal (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    (∫ y, trans d ((szegoTrace D ha).val y) * (szegoTrace D ha).val y ∂D.surfaceMeasure) =
      szegoKernel D ha a :=
  hardy_reproducing D ha (szegoTrace D ha)

end Szego.Geometry
