import SzegoDomain.JumpPairDual

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

lemma right_square (j : Fin d) (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (cutRight D j r f) 2 D.surfaceMeasure :=
  (rotate j).comp_memLp' (left_square hr ((rotate j).comp_memLp' hf))

lemma jumpLeft_square (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (jumpLeft D r f) 2 D.surfaceMeasure :=
  (hf.const_smul (1/2:ℝ)).add (left_square hr hf)

lemma jumpAdj_square (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (jumpAdj D r f) 2 D.surfaceMeasure :=
  (hf.const_smul (1/2:ℝ)).add (adj_square hr hf)

lemma jumpRight_square (j : Fin d) (hr : 0 < r) (hf : MemLp f 2 D.surfaceMeasure) :
    MemLp (jumpRight D j r f) 2 D.surfaceMeasure :=
  (hf.const_smul (1/2:ℝ)).add (right_square j hr hf)

lemma jump_difference (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (p : V) :
    jumpAdj D r f p - jumpLeft D r f p = cutSkew D r f p := by
  rw [jumpAdj,jumpLeft,add_sub_add_left_eq_sub,cut_difference hr hf]

lemma matrix_jump (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    matrixPair D g (jumpLeft D r f) = matrixPair D (jumpAdj D r g) f := by
  have hl : Integrable (fun x => (1/2:ℝ) • (Model.trans d (g x) * f x)) D.surfaceMeasure :=
    (pair_int hg hf).smul (1/2 : ℝ)
  unfold matrixPair
  simp only [jumpLeft,jumpAdj,map_add,map_smul,mul_add,add_mul,mul_smul_comm,smul_mul_assoc]
  rw [integral_add hl (pair_int hg (left_square hr hf)),
    integral_add hl (pair_int (adj_square hr hg) hf),
    matrix_duality hr (hg.integrable (by norm_num)) (hf.integrable (by norm_num))]

theorem jump_duality (hr : 0 < r) (hg : MemLp g 2 D.surfaceMeasure)
    (hf : MemLp f 2 D.surfaceMeasure) :
    scalarPair D g (jumpLeft D r f) = scalarPair D (jumpAdj D r g) f := by
  rw [scalar_matrix hg (jumpLeft_square hr hf),scalar_matrix (jumpAdj_square hr hg) hf,
    matrix_jump hr hg hf]

lemma cutLeft_right (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (c : Ops d) (p : V) :
    cutLeft D r (fun x => f x * c) p = cutLeft D r f p * c := by
  rw [cutLeft,cutLeft,smul_mul_assoc,← mul_int (left_int hr hf p)]
  simp only [mul_assoc]

lemma jumpLeft_right (hr : 0 < r) (hf : Integrable f D.surfaceMeasure) (c : Ops d) (p : V) :
    jumpLeft D r (fun x => f x * c) p = jumpLeft D r f p * c := by
  rw [jumpLeft,jumpLeft,cutLeft_right hr hf,add_mul,smul_mul_assoc]


end Szego.Geometry.Jump
