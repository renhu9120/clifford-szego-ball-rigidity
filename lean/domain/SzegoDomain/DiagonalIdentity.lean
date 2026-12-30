import SzegoDomain.UnitExample

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Variation

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


def deviation (D : SmoothDomain d) (ha : a ∈ D.inner) (y : V) :=
  (szegoTrace D ha).val y - (D.surfaceMeasure.real univ)⁻¹ • (1:Ops d)

lemma area_pos (D : SmoothDomain d) (hd : 0 < d) (ha : a ∈ D.inner) :
    0 < D.surfaceMeasure.real univ := by
  have he := (trace_mass D hd ha).2
  apply ENNReal.toReal_pos _ (measure_ne_top _ _)
  intro hz
  have hh : D.surfaceMeasure = 0 := Measure.measure_univ_eq_zero.mp hz
  generalize (⇑(szegoTrace D ha).val) = g at he
  rw [hh,integral_zero_measure] at he
  exact zero_ne_one he

theorem diagonal_adjoint (ha : a ∈ D.inner) :
    Model.trans d (szegoKernel D ha a) = szegoKernel D ha a := by
  let k := (szegoTrace D ha).val
  rw [← szego_diagonal,← (Model.trans d).integral_comp_comm (inner_integrable D k k)]
  simp only [transpose_mul,transpose_twice]
  rfl

theorem diagonal_identity (hd : 0 < d) (ha : a ∈ D.inner) :
    let H := fun y => Model.trans d (deviation D ha y) * deviation D ha y
    Integrable H D.surfaceMeasure ∧ (∫ y, H y ∂D.surfaceMeasure) =
      szegoKernel D ha a - (D.surfaceMeasure.real univ)⁻¹ • (1:Ops d) := by
  intro H
  let k := (szegoTrace D ha).val
  let b := (D.surfaceMeasure.real univ)⁻¹ • (1:Ops d)
  have hi : Integrable (k : V → Ops d) D.surfaceMeasure := (trace_mass D hd ha).1
  have hm : (∫ y, k y ∂D.surfaceMeasure) = 1 := (trace_mass D hd ha).2
  have ht : Integrable (fun y => Model.trans d (k y)) D.surfaceMeasure := (Model.trans d).integrable_comp hi
  have h1 : (∫ y, deviation D ha y ∂D.surfaceMeasure) = 0 := by
    change (∫ y, k y - b ∂D.surfaceMeasure) = 0
    unfold b
    rw [integral_sub hi (integrable_const _),hm,integral_const,
      smul_inv_smul₀ (area_pos D hd ha).ne',sub_self]
  have h2 : Integrable (deviation D ha) D.surfaceMeasure := hi.sub (integrable_const b)
  have h3 := inner_integrable D k k
  have he (y : V) : H y = Model.trans d (k y) * k y - Model.trans d (k y) * b -
      Model.trans d b * deviation D ha y := by
    change Model.trans d (k y - b) * (k y - b) = _
    rw [map_sub,sub_mul,mul_sub]
    rfl
  have hh : Integrable (fun y => Model.trans d (k y) * b) D.surfaceMeasure := ht.mul_const b
  have hg : Integrable (fun y => Model.trans d b * deviation D ha y) D.surfaceMeasure :=
    h2.const_mul _
  rw [show H = _ from funext he]
  refine ⟨(h3.sub hh).sub hg,?_⟩
  rw [integral_sub (show Integrable (fun y => Model.trans d (k y)*k y - Model.trans d (k y)*b) D.surfaceMeasure from h3.sub hh) hg,integral_sub h3 hh,int_mul h2,h1,mul_zero,sub_zero,
    mul_int ht,(Model.trans d).integral_comp_comm hi,hm,transpose_one,one_mul]
  exact congrArg (· - b) (szego_diagonal D ha)


end Szego.Geometry.Variation
