import SzegoDomain.BoundaryNull

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

lemma unit_of_det {u : Ops d} (hu : u.det ≠ 0) : IsUnit u := by
  have he : IsUnit u.toLinearMap :=
    (LinearMap.isUnit_iff_isUnit_det _).mpr (isUnit_iff_ne_zero.mpr hu)
  let v := LinearMap.toContinuousLinearMap (Ring.inverse u.toLinearMap)
  have hm : u*v = 1 := by
    ext x : 1
    exact DFunLike.congr_fun (Ring.mul_inverse_cancel u.toLinearMap he) x
  exact (Units.mk u v hm (reverse_inverse hm)).isUnit

lemma OpenHarmonic.boundary {ha : a ∈ D.inner} (h : OpenHarmonic D ha) (hd : 2 ≤ n+1) :
    boundaryUnits D ha := by
  filter_upwards [h.lift.boundary_nonzero hd,closed_trace D hd ha,D.ae_mem_boundary] with y hy hw hu
  rw [← hw,← encode_unit_iff,encode_closed D hd ha (wall_closure D hu)]
  exact unit_of_det hy

theorem bad_datum (D : SmoothDomain (n+1)) (hn : 1 < n) {a : W} (ha : a ∈ D.inner)
    (h : OpenHarmonic D ha) (hb : ¬∃ R : ℝ, 0 < R ∧ D.inner = ball a R) :
    boundaryUnits D ha ∧ ∃ φ : Data n,
      ¬ MemLp (firstTerm D ha φ) 2 D.surfaceMeasure ∧
      ¬ MemLp (secondTerm D ha φ) 2 D.surfaceMeasure := by
  have hd : 2 ≤ n+1 := by omega
  have hu := h.boundary hd
  have hbad : ¬ ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure :=
    fun hall => hb (interior_inverse_ball D hn (ha := ha) ⟨hu,h.1,h.2,hall⟩)
  obtain ⟨φ,hφ⟩ := not_forall.mp hbad
  refine ⟨hu,φ,hφ,fun h₂ => hφ ?_⟩
  apply MemLp.ae_eq _ ((wall_l2 D φ.property.continuous.continuousOn).sub h₂)
  filter_upwards [hu,decomposition D hd ha φ] with y hy he
  exact (eq_sub_of_add_eq (he hy)).symm

end Para
end Szego.Geometry
