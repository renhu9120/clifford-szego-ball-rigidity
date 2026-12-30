import SzegoDomain.WeakCompactBound
import SzegoDomain.JumpPairBase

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

def truncKernel (D : SmoothDomain d) (r : ℝ) (x : V) :=
  (Jump.away x r).indicator (kernelSum D 0 x)

lemma truncSchur (D : SmoothDomain d) (hd : 2 ≤ d) (r : ℝ) :
    Schur D (truncKernel D r) (schur_bound D hd).choose := by
  apply (schur_bound D hd).choose_spec.subordinate
  · let S := {p : V × V | r < ‖p.2-p.1‖}
    have hm : MeasurableSet S := (isOpen_lt continuous_const (continuous_snd.sub continuous_fst).norm).measurableSet
    have he : Function.uncurry (truncKernel D r) =
        S.indicator (Function.uncurry (kernelSum D 0)) := by
      funext p
      by_cases hp : p.2 ∈ Jump.away p.1 r
      · exact (indicator_of_mem hp _).trans (indicator_of_mem (show p ∈ S from hp) (Function.uncurry (kernelSum D 0))).symm
      · exact (indicator_of_notMem hp _).trans (indicator_of_notMem (show p ∉ S from hp) (Function.uncurry (kernelSum D 0))).symm
    rw [he];exact (measurableSum D 0).indicator hm
  · intro x y
    unfold truncKernel
    by_cases hy : y ∈ Jump.away x r
    · rw [indicator_of_mem hy]
    · rw [indicator_of_notMem hy,norm_zero];exact norm_nonneg _

set_option synthInstance.maxHeartbeats 120000

def trunc (D : SmoothDomain d) (hd : 2 ≤ d) (r : ℝ) :
    OperatorWall D →L[ℝ] OperatorWall D :=
  (sphereArea d)⁻¹ • (truncSchur D hd r).operator

theorem trunc_ae (D : SmoothDomain d) (hd : 2 ≤ d) (r : ℝ) (u : OperatorWall D) :
    (trunc D hd r u : V → Ops d) =ᶠ[ae D.surfaceMeasure] Jump.cutSkew D r u := by
  rw [trunc,smul_apply]
  filter_upwards [Lp.coeFn_smul (sphereArea d)⁻¹ ((truncSchur D hd r).operator u),
    (truncSchur D hd r).operator_ae u] with x he hh
  have hm : MeasurableSet (Jump.away x r) :=
    (isOpen_lt continuous_const (continuous_id.sub (continuous_const (y := x))).norm).measurableSet
  rw [he,Pi.smul_apply,hh,Jump.cutSkew,← integral_indicator hm]
  simp only [applyK,truncKernel,indicator_mul_left]

theorem cut_bound (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (r : ℝ) (u : OperatorWall D), ∃ v : OperatorWall D,
      (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] Jump.cutSkew D r u ∧ ‖v‖ ≤ C*‖u‖ := by
  have hp := sphereArea_pos (by omega : 0 < d)
  refine ⟨(sphereArea d)⁻¹ * (schur_bound D hd).choose,
    mul_pos (inv_pos.mpr hp) (schur_bound D hd).choose_spec.pos,fun r u =>
    ⟨_,trunc_ae D hd r u,?_⟩⟩
  rw [trunc,smul_apply,norm_smul,Real.norm_of_nonneg (inv_pos.mpr hp).le,mul_assoc]
  exact mul_le_mul_of_nonneg_left ((truncSchur D hd r).norm_bound u) (inv_pos.mpr hp).le


end Szego.Geometry.KS.Weak
