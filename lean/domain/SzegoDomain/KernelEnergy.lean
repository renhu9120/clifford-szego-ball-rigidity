import SzegoDomain.PositiveKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {X : Type} [MeasurableSpace X] {μ : Measure X} [IsFiniteMeasure μ]

namespace PositiveKernel
variable {K : PositiveKernel X} {f g : X → ℝ} {C : ℝ}

def Overlap (μ : Measure X) (K : PositiveKernel X) (C : ℝ) :=
  ∀ x y, (∫ z, K.val x z * K.val y z ∂μ) ≤ C*(K.val x y + K.val y x)

theorem Overlap.double (h : Overlap μ K C) (hg : MemLp g 2 μ) (hp : ∀ x, 0 ≤ g x)
    (x : X) : K.act μ (K.adj.act μ g) x ≤ C*(K.act μ g x + K.adj.act μ g x) := by
  have hi := hg.integrable (by norm_num)
  have hx := (K.row_mem μ x).integrable (by norm_num)
  have ht := K.adj.exchange hx hi
  change K.act μ (K.adj.act μ g) x = ∫ y, g y * K.act μ (K.val x) y ∂μ at ht
  have hj : Integrable (fun y => K.val x y * g y + K.val y x * g y) μ :=
    (K.row_int hi x).add (K.adj.row_int hi x)
  refine ht.trans_le ?_
  unfold act
  rw [← integral_add (K.row_int hi x) (K.adj.row_int hi x),← integral_const_mul]
  apply integral_mono (hg.integrable_mul (K.act_mem hx)) (hj.const_mul C)
  intro y
  change g y * (∫ z, K.val y z * K.val x z ∂μ) ≤
    C*(K.val x y * g y + K.val y x * g y)
  refine (mul_le_mul_of_nonneg_left (h y x) (hp y)).trans_eq ?_
  ring

omit [IsFiniteMeasure μ] in
lemma young (hf : MemLp f 2 μ) (hg : MemLp g 2 μ) (a b : ℝ) :
    2*a*b*(∫ x, f x * g x ∂μ) ≤ a^2 * (∫ x, (f x)^2 ∂μ) + b^2 * (∫ x, (g x)^2 ∂μ) := by
  rw [← integral_const_mul,← integral_const_mul,← integral_const_mul,← integral_add
    (hf.integrable_sq.const_mul _) (hg.integrable_sq.const_mul _)]
  apply integral_mono ((hf.integrable_mul hg).const_mul _)
    ((hf.integrable_sq.const_mul _).add (hg.integrable_sq.const_mul _))
  intro y
  dsimp
  nlinarith [sq_nonneg (a*f y-b*g y)]

theorem Overlap.adjoint (h : Overlap μ K C) (hg : MemLp g 2 μ) (hp : ∀ x, 0 ≤ g x) :
    (∫ y, (K.adj.act μ g y)^2 ∂μ) ≤ 4*C^2*(∫ x, (g x)^2 ∂μ) := by
  have hi := hg.integrable (by norm_num)
  have hb := K.adj.act_mem hi
  have ha := K.act_mem hi
  let B := K.adj.act μ g
  have he : (∫ y, B y^2 ∂μ) = ∫ x, g x * K.act μ B x ∂μ := by
    simp_rw [sq]
    exact (K.exchange hi (hb.integrable (by norm_num))).symm
  have hl : (∫ x, g x * K.act μ B x ∂μ) ≤
      C*((∫ x, g x * K.act μ g x ∂μ) + ∫ x, g x * B x ∂μ) := by
    rw [← integral_add (f := fun x => g x * K.act μ g x) (g := fun x => g x * B x) (hg.integrable_mul ha) (hg.integrable_mul hb),← integral_const_mul]
    have hj : Integrable (fun x => g x * K.act μ g x + g x * B x) μ :=
      (hg.integrable_mul ha).add (hg.integrable_mul hb)
    apply integral_mono (hg.integrable_mul (K.act_mem (hb.integrable (by norm_num))))
      (hj.const_mul C)
    intro x
    exact (mul_le_mul_of_nonneg_left (h.double hg hp x) (hp x)).trans_eq (by unfold B;ring)
  rw [K.exchange hi hi] at hl
  have hu := young hg hb (2*C) 1
  unfold B at he hl
  linarith

theorem Overlap.energy (h : Overlap μ K C) (hc : 0 < C) (hf : MemLp f 2 μ)
    (hp : ∀ x, 0 ≤ f x) :
    (∫ x, (K.act μ f x)^2 ∂μ) ≤ 4*C^2*(∫ x, (f x)^2 ∂μ) := by
  have hi := hf.integrable (by norm_num)
  have hm := K.act_mem hi
  have hh := h.adjoint hm (K.act_nonneg μ hp)
  have hu := young hf (K.adj.act_mem (hm.integrable (by norm_num))) (4*C^2) 1
  have he : (∫ x, f x * K.adj.act μ (K.act μ f) x ∂μ) = ∫ x, (K.act μ f x)^2 ∂μ := by
    rw [← K.exchange (hm.integrable (by norm_num)) hi]
    simp [sq]
  rw [he] at hu
  apply le_of_mul_le_mul_left _ (sq_pos_of_pos hc)
  linarith

end PositiveKernel
end Szego.Geometry.NT
