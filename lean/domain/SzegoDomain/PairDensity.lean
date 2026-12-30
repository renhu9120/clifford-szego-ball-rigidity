import SzegoDomain.NormalAction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma trace_vanish (D : SmoothDomain d) (L : OperatorWall D →L[ℝ] ℝ)
    (hl : ∀ u ∈ regularTraces D (coords d), L u = 0) :
    ∀ u ∈ traceSpace D (coords d), L u = 0 := by
  have hs : Submodule.span ℝ (regularTraces D (coords d)) ≤ L.ker :=
    Submodule.span_le.mpr fun u hu => hl u hu
  exact fun _ hu => (Submodule.span ℝ _).topologicalClosure_minimal hs L.isClosed_ker hu

theorem normal_orthogonal (D : SmoothDomain d) {u v : OperatorWall D}
    (hu : u ∈ traceSpace D (coords d)) (hv : v ∈ traceSpace D (coords d)) :
    ⟪toHilbert D u,toHilbert D (normalAction D v)⟫ = 0 := by
  let L := (innerSL ℝ (toHilbert D u)).comp ((toHilbert D).comp (normalAction D))
  refine trace_vanish D L ?_ v hv
  intro y hy
  let T := (innerSL ℝ (toHilbert D (normalAction D y))).comp (toHilbert D)
  change ⟪toHilbert D u,toHilbert D (normalAction D y)⟫ = 0
  rw [real_inner_comm]
  refine trace_vanish D T ?_ u hu
  intro x hx
  exact (real_inner_comm _ _).trans (regular_pair_zero D hx hy)

theorem project_normal_zero (D : SmoothDomain d) {v : OperatorWall D}
    (hv : v ∈ traceSpace D (coords d)) : szegoProjection D (normalAction D v) = 0 := by
  have he : (0 : HilbertWall D) =
      (hilbertTraces D).starProjection (toHilbert D (normalAction D v)) := by
    symm
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (Submodule.zero_mem _)
    intro w hw
    rw [sub_zero,real_inner_comm,← hilbert_right D w]
    exact normal_orthogonal D hw hv
  change fromHilbert D ((hilbertTraces D).starProjection (toHilbert D (normalAction D v))) = _
  rw [← he,map_zero]

def pairMap (D : SmoothDomain d) (x : OperatorWall D) :=
  (projected D x,projected D (normalAction D x))

/-- Surjectivity only uses orthogonality of H and N H. It does not
require the reverse inclusion of the orthogonal complement identity. -/
theorem pair_onto (D : SmoothDomain d) : Function.Surjective (pairMap D) := by
  rintro ⟨h,k⟩
  refine ⟨h.val + normalAction D k.val,Prod.ext (Subtype.ext ?_) (Subtype.ext ?_)⟩
  · change szegoProjection D (h.val + normalAction D k.val) = h.val
    rw [map_add,szego_fixed D h.property,project_normal_zero D k.property,add_zero]
  · change szegoProjection D (normalAction D (h.val + normalAction D k.val)) = k.val
    rw [map_add,normal_twice,map_add,project_normal_zero D h.property,szego_fixed D k.property,zero_add]

def pairInput (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  pairMap D ∘ weighted D (szegoTrace D ha).val

theorem pair_dense (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (hu : ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y)) :
    DenseRange (pairInput D ha) := by
  have hp : Continuous (projected D) :=
    (szegoProjection D).continuous.subtype_mk (szego_mem D)
  exact (pair_onto D).denseRange.comp (weighted_dense D _ hu)
    (hp.prodMk (hp.comp (normalAction D).continuous))

end Szego.Geometry
