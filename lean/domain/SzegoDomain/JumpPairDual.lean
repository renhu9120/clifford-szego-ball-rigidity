import SzegoDomain.JumpPairFubini

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

def matrixPair (D : SmoothDomain d) (g f : V → Ops d) :=
  ∫ p, Model.trans d (g p) * f p ∂D.surfaceMeasure

def scalarPair (D : SmoothDomain d) (g f : V → Ops d) :=
  ∫ p, Model.tr d (Model.trans d (g p) * f p) ∂D.surfaceMeasure

lemma pair_int (hg : MemLp g 2 D.surfaceMeasure) (hf : MemLp f 2 D.surfaceMeasure) :
    Integrable (fun p => Model.trans d (g p) * f p) D.surfaceMeasure :=
  ((Model.trans d).comp_memLp' hg).integrable_mul hf

lemma scalar_matrix (hg : MemLp g 2 D.surfaceMeasure) (hf : MemLp f 2 D.surfaceMeasure) :
    scalarPair D g f = Model.tr d (matrixPair D g f) :=
  (Model.tr d).integral_comp_comm (pair_int hg hf)

lemma matrix_symm (hg : MemLp g 2 D.surfaceMeasure) (hf : MemLp f 2 D.surfaceMeasure) :
    Model.trans d (matrixPair D g f) = matrixPair D f g := by
  rw [matrixPair,← (Model.trans d).integral_comp_comm (pair_int hg hf)]
  simp only [transpose_mul,transpose_twice,matrixPair]

lemma matrix_adj (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    matrixPair D g (cutAdj D r f) = matrixPair D (cutLeft D r g) f := by
  rw [← matrix_symm (adj_square hr hf) hg,← matrix_symm hf (left_square hr hg)]
  exact congrArg (Model.trans d)
    (matrix_duality hr (hf.integrable (by norm_num)) (hg.integrable (by norm_num))).symm

theorem matrix_skew (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    matrixPair D g (cutSkew D r f) = -(matrixPair D (cutSkew D r g) f) := by
  have hl : matrixPair D g (cutLeft D r f) = matrixPair D (cutAdj D r g) f :=
    matrix_duality hr (hg.integrable (by norm_num)) (hf.integrable (by norm_num))
  have he : matrixPair D g (cutSkew D r f) =
      matrixPair D g (cutAdj D r f) - matrixPair D g (cutLeft D r f) := by
    unfold matrixPair
    simp_rw [← cut_difference hr (hf.integrable (by norm_num)),mul_sub]
    exact integral_sub (pair_int hg (adj_square hr hf)) (pair_int hg (left_square hr hf))
  have hh : matrixPair D (cutSkew D r g) f =
      matrixPair D (cutAdj D r g) f - matrixPair D (cutLeft D r g) f := by
    unfold matrixPair
    simp_rw [← cut_difference hr (hg.integrable (by norm_num)),map_sub,sub_mul]
    exact integral_sub (pair_int (adj_square hr hg) hf) (pair_int (left_square hr hg) hf)
  rw [he,hh,matrix_adj hr hg hf,hl,neg_sub]

theorem cut_duality (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    scalarPair D g (cutLeft D r f) = scalarPair D (cutAdj D r g) f := by
  rw [scalar_matrix hg (left_square hr hf),scalar_matrix (adj_square hr hg) hf]
  exact congrArg (Model.tr d) (matrix_duality hr
    (hg.integrable (by norm_num)) (hf.integrable (by norm_num)))

theorem skew_antisymmetric (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    scalarPair D g (cutSkew D r f) = -(scalarPair D (cutSkew D r g) f) := by
  rw [scalar_matrix hg (skew_square hr hf),scalar_matrix (skew_square hr hg) hf,
    matrix_skew hr hg hf,map_neg]


end Szego.Geometry.Jump
