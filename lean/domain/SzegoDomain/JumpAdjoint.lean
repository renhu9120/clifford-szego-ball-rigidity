import SzegoDomain.JumpPairAdjoint
import SzegoDomain.CliffordJump

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

variable {f g H : Space d → Ops d} {L : NNReal}

open KS.Weak NT
variable {hd : 2 ≤ d}

set_option synthInstance.maxHeartbeats 120000 in
def dualMap (D : SmoothDomain d) (hd : 2 ≤ d) : OperatorWall D →L[ℝ] OperatorWall D :=
  interior D hd + defectMap D hd

def rightMap (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d) :=
  (turn D j).comp ((interior D hd).comp (turn D j))

lemma adjoint_ae (hd : 2 ≤ d) (u : OperatorWall D) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => jumpAdj D t u p) (𝓝[>] 0)
      (𝓝 (dualMap D hd u p)) := by
  filter_upwards [jump_ae hd u,defect_ae hd u,Lp.coeFn_add (interior D hd u)
    (defectMap D hd u)] with p hp hk he
  have hh : dualMap D hd u p = interior D hd u p + defectMap D hd u p := he
  rw [hh]
  refine (hp.add hk).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact (sub_eq_iff_eq_add'.mp (jump_difference (D := D) ht
    ((Lp.memLp u).integrable (by norm_num)) p)).symm

lemma right_ae (hd : 2 ≤ d) (j : Fin d) (u : OperatorWall D) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => jumpRight D j t u p) (𝓝[>] 0)
      (𝓝 (rightMap D hd j u p)) := by
  filter_upwards [jump_ae hd (turn D j u),turn_ae D j u,
    turn_ae D j (interior D hd (turn D j u))] with p hp hu he
  have hh : rightMap D hd j u p = rotate j (interior D hd (turn D j u) p) := he
  rw [hh]
  refine (((rotate j).continuous.tendsto _).comp hp).congr' ?_
  exact Eventually.of_forall fun t => by
    simp only [Function.comp_apply,jumpLeft,map_add,map_smul,hu,rotate_twice,jumpRight,cutRight,
      cutLeft_congr D t (turn_ae D j u)]

theorem adjoint_right (hd : 2 ≤ d) (j : Fin d) (u : OperatorWall D) :
    (dualMap D hd u : V → Ops d) =ᶠ[ae D.surfaceMeasure]
      Jinv D j ((boundaryTurn D j u : V → Ops d) - rightMap D hd j (boundaryTurn D j u)) := by
  filter_upwards [adjoint_ae hd u,right_ae hd j (boundaryTurn D j u),
    ae_all_iff.mpr (fun m => wall_intertwining j (scale_pos m) u)] with p ha hr ht
  have h₁ := ha.comp scale_limit
  have h₂ := (tendsto_const_nhds (x := normalMatrix D p * gamma j)).mul
    (((Model.trans d).continuous.tendsto _).comp
      ((tendsto_const_nhds (x := boundaryTurn D j u p)).sub (hr.comp scale_limit)))
  exact tendsto_nhds_unique (h₁.congr' (Eventually.of_forall ht)) h₂

theorem ks_identity (hd : 2 ≤ d) (u : OperatorWall D) :
    szegoProjection D u + defectMap D hd (szegoProjection D u) = dualMap D hd u := by
  change _ = szegoProjection D u - defectMap D hd (u-szegoProjection D u) + defectMap D hd u
  rw [map_sub];abel


end Szego.Geometry.Jump
