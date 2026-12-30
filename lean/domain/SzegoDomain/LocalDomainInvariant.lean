import SzegoDomain.LocalDomain

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.LocalDomain
open KS Para.Covariance
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {U S W : Set (Space d)} {x y p : Space d}
variable {ρ f g : Space d → ℝ}


lemma boundary_eq {D P : SmoothDomain d} (he : D.inner = P.inner) :
    D.boundary = P.boundary := by
  rw [← D.frontier_inner,← P.frontier_inner,he]

lemma invariant_succ {n : ℕ} {D P : SmoothDomain (n+1)} (he : D.inner = P.inner) :
    EqOn D.normal P.normal D.boundary ∧ D.surfaceMeasure = P.surfaceMeasure := by
  let R := LinearIsometryEquiv.refl ℝ (Space (n+1))
  have ht : similarity 0 1 R = id := by funext y;simp [similarity,R]
  have hb : BijOn (similarity 0 1 R) D.inner P.inner := by
    rw [ht,he];exact bijOn_id _
  have hw : MapsTo (similarity 0 1 R) D.boundary P.boundary := by
    rw [ht,boundary_eq he];exact mapsTo_id _
  let C := similarityChart D P 0 1 one_pos R hb hw
  have hc : C.T = id := ht
  refine ⟨fun y hy => ?_,?_⟩
  · have hh := C.normal hy
    rw [hc,id_eq] at hh
    exact hh
  · have hd : C.density =ᶠ[ae D.surfaceMeasure] 1 := by
      filter_upwards [C.density_ae] with y hy
      apply (ENNReal.toReal_eq_one_iff _).mp
      rw [hy.1,show C.scale y = 1 from rfl,one_pow]
    have ha : C.area = D.surfaceMeasure := (withDensity_congr_ae hd).trans withDensity_one
    have hm := Chart.mapped_area (C := C) (translationDilationWeights D P 0 1 one_pos hb hw)
    rwa [hc,Measure.map_id,ha] at hm

lemma empty_zero_wall (D : SmoothDomain 0) : D.boundary = ∅ := by
  obtain ⟨y,hy⟩ := D.exists_neg
  exact eq_empty_of_forall_notMem fun x hx =>
    hy.ne ((congrArg D.ρ (Subsingleton.elim y x)).trans hx)

lemma zero_area (D : SmoothDomain 0) : D.surfaceMeasure = 0 := by
  have hh := Measure.restrict_eq_self_of_ae_mem D.ae_mem_boundary
  rwa [empty_zero_wall,Measure.restrict_empty,eq_comm] at hh

/-- Pointwise equality of the outward normals and equality of the whole
surface measures for any two global realizations of the same open set. -/
theorem invariant {D P : SmoothDomain d} (he : D.inner = P.inner) :
    D.boundary = P.boundary ∧ EqOn D.normal P.normal D.boundary ∧
      D.surfaceMeasure = P.surfaceMeasure := by
  refine ⟨boundary_eq he,?_⟩
  cases d with
  | zero => exact ⟨fun _ _ => Subsingleton.elim _ _,(zero_area D).trans (zero_area P).symm⟩
  | succ n => exact invariant_succ he


end Szego.Geometry.LocalDomain
