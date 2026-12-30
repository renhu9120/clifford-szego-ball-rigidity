import SzegoDomain.TruncatedAll
import SzegoDomain.JumpPairLimit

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

theorem matrix_pairing (hd : 2 ≤ d) (u v : OperatorWall D) :
    matrixPair D u (interior D hd v) = matrixPair D (dualMap D hd u) v := by
  obtain ⟨_,_,h⟩ := truncated_all D hd
  obtain ⟨g,hg,_,_,hu⟩ := h u
  obtain ⟨k,hk,_,_,hv⟩ := h v
  exact adjoint_pair_of_control hd u v hg hk
    (hu.mono fun _ hp j => (hp _ (scale_pos j)).2.1)
    (hv.mono fun _ hp j => (hp _ (scale_pos j)).1)

theorem adjoint_pair (hd : 2 ≤ d) (u v : OperatorWall D) :
    ⟪toHilbert D u,toHilbert D (interior D hd v)⟫ =
    ⟪toHilbert D (dualMap D hd u),toHilbert D v⟫ := by
  rw [surface_inner,surface_inner]
  exact (scalar_matrix (Lp.memLp u) (Lp.memLp _)).trans
    ((congrArg (Model.tr d) (matrix_pairing hd u v)).trans
    (scalar_matrix (Lp.memLp _) (Lp.memLp v)).symm)

lemma dual_decomp (hd : 2 ≤ d) (u : OperatorWall D) :
    dualMap D hd u = interior D hd u + defectMap D hd u := rfl

theorem defect_skew (hd : 2 ≤ d) (u v : OperatorWall D) :
    ⟪toHilbert D u,toHilbert D (defectMap D hd v)⟫ =
    -⟪toHilbert D (defectMap D hd u),toHilbert D v⟫ := by
  have h (u v : OperatorWall D) := adjoint_pair hd u v
  simp only [dual_decomp,map_add,inner_add_left] at h
  have h₁ := h u v
  have h₂ := h v u
  rw [real_inner_comm (toHilbert D (interior D hd u)),real_inner_comm (toHilbert D u),
    real_inner_comm (toHilbert D u)] at h₂
  linarith

theorem defect_self (D : SmoothDomain d) (hd : 2 ≤ d) (u : OperatorWall D) :
    ⟪toHilbert D u,toHilbert D (defectMap D hd u)⟫ = 0 := by
  have h := defect_skew hd u u
  rw [real_inner_comm (toHilbert D u)] at h
  linarith

set_option synthInstance.maxHeartbeats 140000
set_option maxHeartbeats 500000

theorem ks_injective (D : SmoothDomain d) (hd : 2 ≤ d) :
    Function.Injective (ContinuousLinearMap.id ℝ (OperatorWall D) + defectMap D hd) := by
  have hh (u : OperatorWall D) (h : u + defectMap D hd u = 0) : u = 0 := by
    have ht : defectMap D hd u = -u := eq_neg_of_add_eq_zero_right h
    have he := defect_self D hd u
    rw [ht,map_neg,inner_neg_right,neg_eq_zero,inner_self_eq_zero] at he
    rw [← hilbert_left D u,he,map_zero]
  intro u v he
  apply sub_eq_zero.mp
  apply hh
  exact (map_sub (ContinuousLinearMap.id ℝ (OperatorWall D) + defectMap D hd) u v).trans
    (sub_eq_zero.mpr he)


end Szego.Geometry.Jump
