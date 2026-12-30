import SzegoDomain.Frobenius

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def hilbertTraces (D : SmoothDomain d) : Submodule ℝ (HilbertWall D) :=
  (traceSpace D (coords d)).comap (fromHilbert D).toLinearMap

instance (D : SmoothDomain d) : CompleteSpace (hilbertTraces D) := by
  have h : IsClosed (hilbertTraces D : Set (HilbertWall D)) :=
    (closed_traceSpace D (coords d)).preimage (fromHilbert D).continuous
  exact h.completeSpace_coe

/-- Orthogonal projection for the real trace pairing on the surface. -/
def szegoProjection (D : SmoothDomain d) : OperatorWall D →L[ℝ] OperatorWall D :=
  (fromHilbert D).comp ((hilbertTraces D).starProjection.comp (toHilbert D))

theorem szego_mem (D : SmoothDomain d) (f : OperatorWall D) :
    szegoProjection D f ∈ traceSpace D (coords d) :=
  (hilbertTraces D).starProjection_apply_mem (toHilbert D f)

lemma hilbert_mem (D : SmoothDomain d) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) : toHilbert D h ∈ hilbertTraces D := by
  change fromHilbert D (toHilbert D h) ∈ traceSpace D (coords d)
  rwa [hilbert_left]

theorem szego_fixed (D : SmoothDomain d) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) : szegoProjection D h = h := by
  change fromHilbert D ((hilbertTraces D).starProjection (toHilbert D h)) = h
  rw [Submodule.starProjection_eq_self_iff.mpr (hilbert_mem D hh),hilbert_left]

theorem szego_orthogonal (D : SmoothDomain d) (f : OperatorWall D) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) :
    (∫ y, Model.tr d (trans d (h y) * ((f - szegoProjection D f : OperatorWall D) y))
      ∂D.surfaceMeasure) = 0 := by
  rw [← surface_inner, map_sub]
  change ⟪toHilbert D h, toHilbert D f - toHilbert D (fromHilbert D
    ((hilbertTraces D).starProjection (toHilbert D f)))⟫ = 0
  rw [hilbert_right]
  exact (Submodule.mem_orthogonal _ _).mp (Submodule.sub_starProjection_mem_orthogonal _)
    _ (hilbert_mem D hh)

lemma adjoint_test {g : V → Ops d} {x : V} (hg : ContDiffAt ℝ 1 g x)
    (hr : rightD (axes d) (coords d ∘ axes d) g x = 0) (c : Ops d) :
    leftD (axes d) (coords d ∘ axes d) (fun y => trans d (g y) * c) x = 0 := by
  have ht := congrArg (trans d) hr
  rw [rightD,map_sum,map_zero] at ht
  simp only [Function.comp_apply,transpose_mul,coords_axis,transpose_gamma] at ht
  have he (v : V) : pd v (fun y => trans d (g y) * c) x = trans d (pd v g x) * c := by
    let L := ((ContinuousLinearMap.mul ℝ (Ops d)).flip c).comp (trans d)
    exact DFunLike.congr_fun (L.hasFDerivAt.comp x
      (hg.differentiableAt (by simp)).hasFDerivAt).fderiv v
  simp only [leftD,Function.comp_apply,he,coords_axis,← mul_assoc,← Finset.sum_mul,ht,zero_mul]

/-- Testing orthogonality on all constant right multiples upgrades a
single real inner product to an operator-valued identity. -/
theorem szego_moment (D : SmoothDomain d) (f : OperatorWall D)
    {g : V → Ops d} (hg : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 g x)
    (hr : ∀ x ∈ D.inner, rightD (axes d) (coords d ∘ axes d) g x = 0) :
    (∫ y, g y * (f - szegoProjection D f : OperatorWall D) y ∂D.surfaceMeasure) = 0 := by
  let u := f - szegoProjection D f
  let c := ∫ y, g y * u y ∂D.surfaceMeasure
  let h := fun y => trans d (g y) * c
  have hs : D.boundary ⊆ closure D.inner := by
    rw [← D.frontier_inner];exact frontier_subset_closure
  have hc (y) (hy : y ∈ closure D.inner) : ContDiffAt ℝ 1 h y :=
    ((trans d).contDiff.contDiffAt.comp y (hg y hy)).mul contDiffAt_const
  have hm := wall_l2 D (f := h) (fun x hx => (hc x (hs hx)).continuousAt.continuousWithinAt)
  have hreg : hm.toLp h ∈ regularTraces D (coords d) :=
    ⟨h,hc,fun x hx => adjoint_test (hg x (subset_closure hx)) (hr x hx) c,hm.coeFn_toLp⟩
  have hh : hm.toLp h ∈ traceSpace D (coords d) :=
    (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
      (Submodule.subset_span hreg)
  have hi : Integrable (fun y => g y * u y) D.surfaceMeasure :=
    (wall_l2 D (f := g) (fun x hx => (hg x (hs hx)).continuousAt.continuousWithinAt)).integrable_mul
      (Lp.memLp u)
  let L := (Model.tr d).comp (ContinuousLinearMap.mul ℝ (Ops d) (trans d c))
  apply (axes_pairing d).definite c
  change L c = 0
  unfold c
  rw [← L.integral_comp_comm hi]
  refine Eq.trans (integral_congr_ae ?_) (szego_orthogonal D f hh)
  filter_upwards [hm.coeFn_toLp] with y hy
  rw [hy]
  change Model.tr d (trans d c * (g y * u y)) =
    Model.tr d (trans d (trans d (g y) * c) * u y)
  rw [transpose_mul,transpose_twice,mul_assoc]

end Szego.Geometry
