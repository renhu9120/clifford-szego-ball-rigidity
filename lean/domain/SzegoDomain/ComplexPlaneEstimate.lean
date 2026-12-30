import SzegoDomain.ComplexPlaneDirichlet

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open NT
variable {F G A B φ : Space 2 → Cl 1} {s : Side} {r : ℝ}

theorem ZeroFree.estimate (h : ZeroFree hp) (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData Ω,
      maximalNorm Ω r (fun x => leftInv hp x * leftSquare (by decide) hp u x) +
      maximalNorm Ω r (fun x => conjugate (rightSquare (by decide) hp u x * rightInv hp x)) ≤
        C * dataNorm Ω u := by
  have hd : 2 ≤ 1+1 := by decide
  obtain ⟨b,hb,hB⟩ := h.bounded
  obtain ⟨C,hC,hc⟩ := maximal_of_hardy hr (d := 2) (by decide) Ω
  obtain ⟨M,hM,hm⟩ := weight_norm (n := 1) hd hp
  let T := (szegoProjection Ω).comp ((rightAction Ω (gamma 0)).comp (normalAction Ω))
  let L₀ := b * ‖decode 1‖
  let K := ‖barMap 1‖ * (b * ‖fromLeft .right 1‖)
  have hL : 0 ≤ L₀ := by unfold L₀;positivity
  have hK : 0 ≤ K := by unfold K;positivity
  refine ⟨C*L₀*(‖szegoProjection Ω‖*M)+C*K*(‖T‖*M),by positivity,?_⟩
  intro u
  let v := squareWeight hd hp u
  let w := rightAction Ω (gamma 0) (normalAction Ω v)
  rw [add_mul]
  apply add_le_add
  · refine (hc (projected Ω v) _ L₀ hL ?_).trans ?_
    · intro y hy
      refine (norm_mul_le _ _).trans ?_
      unfold L₀
      rw [mul_assoc]
      exact mul_le_mul (hB y (subset_closure hy)).1 ((decode 1).le_opNorm _) (norm_nonneg _) hb.le
    · rw [mul_assoc (C*L₀),mul_assoc ‖szegoProjection Ω‖]
      exact mul_le_mul_of_nonneg_left (((szegoProjection Ω).le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (hm u) (norm_nonneg (szegoProjection Ω)))) (by positivity)
  · refine (hc (projected Ω w) _ K hK ?_).trans ?_
    · intro y hy
      rw [← barMap_eq,right_input_raw]
      refine ((barMap 1).le_opNorm _).trans ?_
      unfold K
      rw [mul_assoc ‖barMap 1‖]
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg (barMap 1))
      refine (norm_mul_le _ _).trans ?_
      rw [mul_comm _ ‖rightInv hp y‖,mul_assoc]
      exact mul_le_mul (hB y (subset_closure hy)).2 ((fromLeft .right 1).le_opNorm _)
        (norm_nonneg _) hb.le
    · rw [mul_assoc (C*K),mul_assoc ‖T‖]
      exact mul_le_mul_of_nonneg_left ((T.le_opNorm v).trans
        (mul_le_mul_of_nonneg_left (hm u) (norm_nonneg T))) (by positivity)

theorem ZeroFree.fixed (h : ZeroFree hp) :
    Both Ω hp ∧ First Ω hp ∧
      ∀ u : SquareData Ω, ∀ r : ℝ, 1 < r →
        DirichletSolution Ω r u.val (fixedField (by decide) hp (leftInv hp) (rightInv hp) u) :=
  ⟨⟨leftInv hp,rightInv hp,h.admissible⟩,h.first,fun u _ hr => h.dirichlet u hr⟩


end Szego.Geometry.Para.Plane
