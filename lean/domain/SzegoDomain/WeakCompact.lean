import SzegoDomain.WeakCompactApprox
import SzegoDomain.WeakCompactCut

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

lemma operator_add {R : V → V → Ops d} {C : ℝ}
    (hK : Schur D K A) (hL : Schur D L B) (hR : Schur D R C)
    (he : ∀ x y, K x y = L x y + R x y) :
    hK.operator = hL.operator + hR.operator := by
  apply ContinuousLinearMap.ext
  intro u
  rw [add_apply]
  apply Lp.ext
  filter_upwards [hK.operator_ae u,hL.operator_ae u,hR.operator_ae u,
    Lp.coeFn_add (hL.operator u) (hR.operator u),hL.integrable u,hR.integrable u]
    with x hk hl hr hh hi hj
  rw [hk,hh,Pi.add_apply,hl,hr,applyK,applyK,applyK,← integral_add hi hj]
  exact integral_congr_ae (Eventually.of_forall fun y => by dsimp only;rw [he,add_mul])

set_option synthInstance.maxHeartbeats 120000 in
theorem wallK_compact (D : SmoothDomain d) (hd : 2 ≤ d) :
    IsCompactOperator (wallK D hd) := by
  have hc : IsClosed {L : OperatorWall D →L[ℝ] OperatorWall D | IsCompactOperator L} :=
    isClosed_setOfPred_isCompactOperator
  change wallK D hd ∈ {L : OperatorWall D →L[ℝ] OperatorWall D | IsCompactOperator L}
  rw [← hc.closure_eq]
  refine (Metric.mem_closure_iff (s := {L : OperatorWall D →L[ℝ] OperatorWall D | IsCompactOperator L})
    (a := wallK D hd)).mpr ?_
  intro ε hε
  obtain ⟨m,hm⟩ := rem_small D hd (half_pos hε)
  let F := far_schur D hd m
  refine ⟨F.operator,F.compact_continuous (far_cont _ _),?_⟩
  have he : wallK D hd = F.operator + hm.operator := by
    apply operator_add
    intro x y
    rw [farPart,remPart,← add_smul,sub_add_cancel,one_smul]
  have hh : dist (wallK D hd) F.operator = ‖wallK D hd - F.operator‖ :=
    dist_eq_norm (wallK D hd) F.operator
  rw [hh,he,add_sub_cancel_left]
  exact hm.op_norm.trans_lt (half_lt_self hε)


end Szego.Geometry.KS.Weak
