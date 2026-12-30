import SzegoDomain.JumpPairTurn

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

lemma Jinv_half (D : SmoothDomain d) (j : Fin d) (r : ℝ) (g : V → Ops d) (p : V) :
    Jinv D j (g - jumpRight D j r g) p =
      (1/2:ℝ) • Jinv D j g p - Jinv D j (cutRight D j r g) p := by
  rw [Jinv,Pi.sub_apply,jumpRight,map_sub,map_add,map_smul,mul_sub,mul_add,
    mul_smul_comm,Jinv,Jinv]
  module

/-- For every positive truncation radius the half-jump terms combine
with the right transform to give the conjugate of the left adjoint. -/
theorem jump_intertwining (j : Fin d) (hr : 0 < r) (hf : Integrable f D.surfaceMeasure)
    (hp : p ∈ D.boundary) :
    jumpAdj D r f p = Jinv D j (J D j f - jumpRight D j r (J D j f)) p := by
  rw [Jinv_half,Jinv_J j _ hp,cut_turn j hr hf,sub_neg_eq_add,jumpAdj]

theorem jump_split (j : Fin d) (hr : 0 < r) (hf : Integrable f D.surfaceMeasure)
    (hp : p ∈ D.boundary) :
    J D j (jumpAdj D r f) p = J D j f p - jumpRight D j r (J D j f) p := by
  have he := jump_intertwining j hr hf hp
  have hh := congrArg (fun z => Model.trans d z * conjugateNormal D j p) he
  exact hh.trans (J_Jinv j _ hp)

theorem wall_intertwining (j : Fin d) (hr : 0 < r) (u : OperatorWall D) :
    jumpAdj D r u =ᶠ[ae D.surfaceMeasure]
    Jinv D j ((boundaryTurn D j u : V → Ops d) - jumpRight D j r (boundaryTurn D j u)) := by
  have hu := (Lp.memLp u).integrable (by norm_num)
  have ht := J_ae D j u
  filter_upwards [D.ae_mem_boundary,ht] with p hp hh
  rw [jump_intertwining j hr hu hp,Jinv,Jinv,Pi.sub_apply,Pi.sub_apply,jumpRight,jumpRight,
    cutRight_congr D j r ht,hh]

theorem wall_duality (j : Fin d) (hr : 0 < r) (u v : OperatorWall D) :
    scalarPair D u (jumpLeft D r v) =
      scalarPair D (Jinv D j ((boundaryTurn D j u : V → Ops d) -
        jumpRight D j r (boundaryTurn D j u))) v := by
  rw [jump_duality hr (Lp.memLp u) (Lp.memLp v),scalarPair,scalarPair]
  apply integral_congr_ae
  filter_upwards [wall_intertwining j hr u] with y hy
  rw [hy]


end Szego.Geometry.Jump
