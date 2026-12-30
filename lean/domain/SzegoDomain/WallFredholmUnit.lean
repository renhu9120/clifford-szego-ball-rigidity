import SzegoDomain.WallFredholmCompact
import SzegoDomain.JumpDuality

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Fredholm
open Szego.Model KS.Weak
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d}
variable {u v : WallMap D} {K : Family d} {t : ℝ}


open Jump

lemma unit_of_compact {X : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
    {T : EndSp X} (ht : IsCompactOperator T)
    (hinj : Function.Injective (ContinuousLinearMap.id ℝ X + T)) :
    IsUnit (ContinuousLinearMap.id ℝ X + T) := by
  rcases ht.hasEigenvalue_or_mem_resolventSet (show (-1:ℝ) ≠ 0 by norm_num) with he|he
  · obtain ⟨x,hx⟩ := he.exists_hasEigenvector
    have hh : T x = -x := by
      have hh := hx.apply_eq_smul
      rw [neg_one_smul] at hh
      exact hh
    apply False.elim
    apply hx.2
    apply hinj
    rw [map_zero,add_apply,ContinuousLinearMap.id_apply,hh,add_neg_cancel]
  · rw [spectrum.mem_resolventSet_iff,map_neg,map_one,← neg_add',IsUnit.neg_iff] at he
    exact he

theorem l2_unit (D : SmoothDomain d) (hd : 2 ≤ d) :
    IsUnit (ContinuousLinearMap.id ℝ (OperatorWall D) + defectMap D hd) :=
  unit_of_compact ((wallK_compact D hd).smul (sphereArea d)⁻¹) (ks_injective D hd)

set_option synthInstance.maxHeartbeats 120000 in
theorem l2_bijective (D : SmoothDomain d) (hd : 2 ≤ d) :
    Function.Bijective (ContinuousLinearMap.id ℝ (OperatorWall D) + defectMap D hd) :=
  ContinuousLinearMap.isUnit_iff_bijective.mp (l2_unit D hd)

def defect (D : SmoothDomain d) (hd : 2 ≤ d) : EndSp (WallMap D) :=
  (sphereArea d)⁻¹ • (corrected_weak (normal_factor D).choose_spec).op D hd 0 le_rfl

lemma defect_value (D : SmoothDomain d) (hd : 2 ≤ d) (u : WallMap D) (x : D.boundary) :
    defect D hd u x = (sphereArea d)⁻¹ • integralOp D 0 (zeroOff D u) x := by
  have he : restrictWall D (zeroOff_cont D u) = u := by
    ext x : 1
    exact zeroOff_on u x.property
  have hh := corrected_op (normal_factor D).choose_spec hd (zeroOff_cont D u) x
  rw [he] at hh
  rw [defect,smul_apply,ContinuousMap.smul_apply,hh]

theorem defect_compact (D : SmoothDomain d) (hd : 2 ≤ d) : IsCompactOperator (defect D hd) :=
  (compact D hd (corrected_weak (normal_factor D).choose_spec)).smul (sphereArea d)⁻¹


end Szego.Geometry.KS.Fredholm
