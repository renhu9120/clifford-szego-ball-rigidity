import SzegoDomain.WeakCompact
import SzegoDomain.SmoothClosure
import SzegoDomain.DirectExpansionProof
import SzegoDomain.CollarHessianDensity
import SzegoDomain.JumpAdjoint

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

lemma pair_limit {b : ℕ → V → Ops d} {g : V → ℝ} (u v : OperatorWall D)
    (hs : ∀ j, MemLp (b j) 2 D.surfaceMeasure)
    (ht : ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun j => b j p) atTop (𝓝 (v p)))
    (hg : MemLp g 2 D.surfaceMeasure)
    (hb : ∀ᵐ p ∂D.surfaceMeasure, ∀ j, ‖b j p‖ ≤ g p) :
    Tendsto (fun j => matrixPair D u (b j)) atTop (𝓝 (matrixPair D u v)) := by
  have hi := ((Model.trans d).comp_memLp u).norm.integrable_mul hg
  refine tendsto_integral_of_dominated_convergence _ (fun j =>
    (pair_int (Lp.memLp u) (hs j)).aestronglyMeasurable) hi ?_ ?_
  · intro j
    filter_upwards [hb] with p hp
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_left (hp j) (norm_nonneg _))
  · filter_upwards [ht] with p hp
    exact tendsto_const_nhds.mul hp

theorem adjoint_pair_of_control (hd : 2 ≤ d) (u v : OperatorWall D)
    {g h : V → ℝ} (hg : MemLp g 2 D.surfaceMeasure) (hh : MemLp h 2 D.surfaceMeasure)
    (hu : ∀ᵐ p ∂D.surfaceMeasure, ∀ j, ‖jumpAdj D (scaleTime j) u p‖ ≤ g p)
    (hv : ∀ᵐ p ∂D.surfaceMeasure, ∀ j, ‖jumpLeft D (scaleTime j) v p‖ ≤ h p) :
    matrixPair D u (interior D hd v) = matrixPair D (dualMap D hd u) v := by
  have ha := pair_limit v (dualMap D hd u) (b := fun j => jumpAdj D (scaleTime j) u)
    (fun j => jumpAdj_square (scale_pos j) (Lp.memLp u))
    ((adjoint_ae hd u).mono fun _ he => he.comp scale_limit) hg hu
  have hl := pair_limit u (interior D hd v) (b := fun j => jumpLeft D (scaleTime j) v)
    (fun j => jumpLeft_square (scale_pos j) (Lp.memLp v))
    ((jump_ae hd v).mono fun _ he => he.comp scale_limit) hh hv
  have ht := ((Model.trans d).continuous.tendsto _).comp ha
  rw [matrix_symm (Lp.memLp v) (Lp.memLp _)] at ht
  apply tendsto_nhds_unique hl
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  dsimp only [Function.comp_apply]
  rw [matrix_symm (Lp.memLp v) (jumpAdj_square (scale_pos j) (Lp.memLp u)),
    matrix_jump (scale_pos j) (Lp.memLp u) (Lp.memLp v)]

set_option synthInstance.maxHeartbeats 160000
set_option maxHeartbeats 600000
lemma compact_defect (D : SmoothDomain d) (hd : 2 ≤ d) : IsCompactOperator (defectMap D hd) :=
  (wallK_compact D hd).smul ((sphereArea d)⁻¹)

theorem projection_compact (D : SmoothDomain d) (hd : 2 ≤ d) :
    IsCompactOperator (szegoProjection D - interior D hd) := by
  have he : szegoProjection D - interior D hd = (defectMap D hd).comp
      (ContinuousLinearMap.id ℝ _ - szegoProjection D) := by rw [interior,sub_sub_cancel]
  rw [he]
  exact (compact_defect D hd).comp_clm _


end Szego.Geometry.Jump
