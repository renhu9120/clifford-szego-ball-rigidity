import SzegoDomain.WeightedData

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

theorem weighted_dense (D : SmoothDomain d) (k : OperatorWall D)
    (hu : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y)) : DenseRange (weighted D k) := by
  let S := weightedSpace D k
  let T := S.topologicalClosure
  have hc : IsClosed (T : Set (HilbertWall D)) := S.isClosed_topologicalClosure
  letI : CompleteSpace T := hc.completeSpace_coe
  have he : Tᗮ = ⊥ := by
    apply eq_bot_iff.mpr
    intro v hv
    let u := fromHilbert D v
    have hp (φ : SmoothData d) : ⟪toHilbert D u,toHilbert D (weighted D k φ)⟫ = 0 := by
      unfold u
      rw [hilbert_right]
      exact (Submodule.mem_orthogonal' T v).mp hv _ (S.le_topologicalClosure ⟨φ,rfl⟩)
    have h0 : u = 0 := by
      apply Lp.ext
      filter_upwards [weighted_annihilator D k u hp,hu,Lp.coeFn_zero (Ops d) 2 D.surfaceMeasure]
        with y hy hunit hz
      have ht : trans d (u y) = 0 := hunit.mul_left_inj.mp (hy.trans (zero_mul _).symm)
      rw [hz,← transpose_twice (u y),ht,map_zero,Pi.zero_apply]
    change v = 0
    exact (hilbert_right D v).symm.trans ((congrArg (toHilbert D) h0).trans (map_zero _))
  have hd : DenseRange (toHilbert D ∘ weighted D k) := by
    rw [denseRange_iff_closure_range]
    change closure (S : Set (HilbertWall D)) = _
    rw [← Submodule.topologicalClosure_coe,show S.topologicalClosure = ⊤ from
      Submodule.orthogonal_eq_bot_iff.mp he]
    rfl
  have hs : Function.Surjective (fromHilbert D) := fun x => ⟨_,hilbert_left D x⟩
  have h := hs.denseRange.comp hd (fromHilbert D).continuous
  simpa only [Function.comp_def,hilbert_left] using h

def projected (D : SmoothDomain d) (g : OperatorWall D) : traceSpace D (coords d) :=
  ⟨szegoProjection D g,szego_mem D g⟩

def firstInput (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  projected D ∘ weighted D (szegoTrace D ha).val

theorem projected_onto (D : SmoothDomain d) : Function.Surjective (projected D) := by
  intro h
  exact ⟨h.val,Subtype.ext (szego_fixed D h.property)⟩

theorem first_dense (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    (hu : ∀ᵐ y ∂D.surfaceMeasure, IsUnit ((szegoTrace D ha).val y)) :
    DenseRange (firstInput D ha) :=
  (projected_onto D).denseRange.comp (weighted_dense D _ hu)
    ((szegoProjection D).continuous.subtype_mk (szego_mem D))

end Szego.Geometry
