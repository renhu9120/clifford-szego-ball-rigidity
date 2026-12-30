import SzegoDomain.EvenAlgebra

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def evenWall (D : SmoothDomain d) : OperatorWall D →L[ℝ] OperatorWall D :=
  (evenPart d).compLpL 2 D.surfaceMeasure

lemma evenWall_ae (D : SmoothDomain d) (h : OperatorWall D) :
    (evenWall D h : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => evenPart d (h y) :=
  (evenPart d).coeFn_compLpL h

theorem evenWall_fixed (D : SmoothDomain d) (h : OperatorWall D) :
    evenWall D h = h ↔ ∀ᵐ y ∂D.surfaceMeasure, h y ∈ evenAlg d := by
  constructor
  · intro he
    have eq := evenWall_ae D h
    rw [he] at eq
    filter_upwards [eq] with y hy
    exact (show h y = evenPart d (h y) from hy).symm ▸ part_mem (h y)
  · intro hh
    apply Lp.ext
    filter_upwards [evenWall_ae D h,hh] with y hy ht
    exact hy.trans (part_fixed ht)

lemma evenWall_regular (D : SmoothDomain d) (hd : 0 < d) {h : OperatorWall D}
    (hh : h ∈ regularTraces D (coords d)) :
    evenWall D h ∈ regularTraces D (coords d) := by
  obtain ⟨f,hf,hl,he⟩ := hh
  refine ⟨evenPart d ∘ f, fun x hx => (evenPart d).contDiff.contDiffAt.comp x (hf x hx),
    fun x hx => part_monogenic hd
      ((hf x (subset_closure hx)).differentiableAt (by simp)) (hl x hx),?_⟩
  exact (evenWall_ae D h).trans (he.fun_comp (evenPart d))

lemma evenWall_invariant (D : SmoothDomain d) (hd : 0 < d) {h : OperatorWall D}
    (hh : h ∈ traceSpace D (coords d)) : evenWall D h ∈ traceSpace D (coords d) := by
  have hs : regularTraces D (coords d) ⊆
      (evenWall D) ⁻¹' (traceSpace D (coords d) : Set (OperatorWall D)) :=
    fun _ hx => (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
      (Submodule.subset_span (evenWall_regular D hd hx))
  exact closure_minimal hs ((closed_traceSpace D _).preimage
    (evenWall D).continuous) (regular_dense D hh)

lemma evenWall_adjoint (D : SmoothDomain d) (u v : OperatorWall D) :
    ⟪toHilbert D (evenWall D u),toHilbert D v⟫ =
      ⟪toHilbert D u,toHilbert D (evenWall D v)⟫ := by
  rw [surface_inner,surface_inner]
  apply integral_congr_ae
  filter_upwards [evenWall_ae D u,evenWall_ae D v] with y hy hz
  rw [hy,hz,← frobenius,← frobenius,part_self]

theorem evenWall_commutes (D : SmoothDomain d) (hd : 0 < d) (f : OperatorWall D) :
    szegoProjection D (evenWall D f) = evenWall D (szegoProjection D f) := by
  let p := szegoProjection D f
  have hp := evenWall_invariant D hd (szego_mem D f)
  have he : (hilbertTraces D).starProjection (toHilbert D (evenWall D f)) =
      toHilbert D (evenWall D p) := by
    apply Submodule.eq_starProjection_of_mem_of_inner_eq_zero (hilbert_mem D hp)
    intro w hw
    rw [← map_sub,← map_sub,← hilbert_right D w,evenWall_adjoint,real_inner_comm]
    rw [surface_inner]
    exact szego_orthogonal D f (evenWall_invariant D hd hw)
  change fromHilbert D ((hilbertTraces D).starProjection (toHilbert D (evenWall D f))) = _
  rw [he,hilbert_left]

theorem projected_even (D : SmoothDomain d) (hd : 0 < d) {f : OperatorWall D}
    (hf : ∀ᵐ y ∂D.surfaceMeasure, f y ∈ evenAlg d) :
    ∀ᵐ y ∂D.surfaceMeasure, szegoProjection D f y ∈ evenAlg d := by
  rw [← evenWall_fixed,← evenWall_commutes D hd,(evenWall_fixed D f).mpr hf]

theorem trace_even (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner) :
    ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y ∈ evenAlg d := by
  apply projected_even D hd (f := datumLp D ha)
  filter_upwards [(datum_l2 D ha).coeFn_toLp] with y hy
  rw [show datumLp D ha y = _ from hy,cauchyDatum,normalWeight,cauchy,
    smul_mul_assoc,mul_smul_comm]
  exact (evenAlg d).smul_mem ((evenAlg d).smul_mem (even_product _ _) _) _

end Szego.Geometry
