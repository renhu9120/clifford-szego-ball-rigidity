import SzegoDomain.SmoothRigidity
import Mathlib.MeasureTheory.Function.L2Space
import Mathlib.Analysis.InnerProductSpace.Projection.Basic

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

abbrev Coeff (d : ℕ) := EuclideanSpace ℝ (Blade d × Blade d)

def flatten (d : ℕ) : Ops d →L[ℝ] Coeff d :=
  (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Blade d × Blade d => ℝ)).symm.toContinuousLinearMap.comp
    (ContinuousLinearMap.pi fun i => Model.entry i.1 i.2)

def assemble (d : ℕ) : Coeff d →L[ℝ] Ops d :=
  ∑ i : Blade d, ∑ j : Blade d, (EuclideanSpace.proj (𝕜 := ℝ) (i,j)).smulRight
    ((ContinuousLinearMap.proj i : Spin d →L[ℝ] ℝ).smulRight (Model.basis j))

lemma assemble_entry (v : Coeff d) (i j : Blade d) :
    assemble d v (Model.basis i) j = v (i,j) := by
  simp [assemble, sum_apply, Finset.sum_apply, Model.basis, Pi.single_apply, ite_smul,ite_apply]

lemma assemble_flatten (F : Ops d) : assemble d (flatten d F) = F := by
  apply Model.basis_ext
  intro i j
  rw [assemble_entry]
  rfl

lemma flatten_assemble (v : Coeff d) : flatten d (assemble d v) = v := by
  ext i
  exact assemble_entry v i.1 i.2

lemma transpose_twice (F : Ops d) : trans d (trans d F) = F := by
  apply Model.basis_ext
  intro i j
  rw [trans_entry,trans_entry]

lemma frobenius (F G : Ops d) :
    ⟪flatten d F, flatten d G⟫ = Model.tr d (trans d F * G) := by
  rw [PiLp.inner_apply,Fintype.sum_prod_type,Model.tr,sum_apply]
  apply Finset.sum_congr rfl
  intro i _
  change (∑ j, ⟪F (Model.basis i) j, G (Model.basis i) j⟫) =
    trans d F (G (Model.basis i)) i
  rw [Model.expand (trans d F)]
  simp [trans_entry,mul_comm]

abbrev HilbertWall (D : SmoothDomain d) := WallLp D (Coeff d)
abbrev OperatorWall (D : SmoothDomain d) := WallLp D (Ops d)
def toHilbert (D : SmoothDomain d) : OperatorWall D →L[ℝ] HilbertWall D :=
  (flatten d).compLpL 2 D.surfaceMeasure
def fromHilbert (D : SmoothDomain d) : HilbertWall D →L[ℝ] OperatorWall D :=
  (assemble d).compLpL 2 D.surfaceMeasure

@[simp] lemma hilbert_left (D : SmoothDomain d) (u : OperatorWall D) :
    fromHilbert D (toHilbert D u) = u := by
  apply Lp.ext
  filter_upwards [(assemble d).coeFn_compLpL (toHilbert D u),
    (flatten d).coeFn_compLpL u] with y hy he
  exact hy.trans ((congrArg (assemble d) he).trans (assemble_flatten (u y)))

@[simp] lemma hilbert_right (D : SmoothDomain d) (u : HilbertWall D) :
    toHilbert D (fromHilbert D u) = u := by
  apply Lp.ext
  filter_upwards [(flatten d).coeFn_compLpL (fromHilbert D u),
    (assemble d).coeFn_compLpL u] with y hy he
  exact hy.trans ((congrArg (flatten d) he).trans (flatten_assemble (u y)))

theorem surface_inner (D : SmoothDomain d) (u v : OperatorWall D) :
    ⟪toHilbert D u, toHilbert D v⟫ =
      ∫ y, Model.tr d (trans d (u y) * v y) ∂D.surfaceMeasure := by
  rw [L2.inner_def]
  apply integral_congr_ae
  filter_upwards [(flatten d).coeFn_compLpL u,(flatten d).coeFn_compLpL v] with y hu hv
  rw [show toHilbert D u y = _ from hu,show toHilbert D v y = _ from hv,frobenius]

end Szego.Geometry
