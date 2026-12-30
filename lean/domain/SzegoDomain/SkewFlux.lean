import SzegoDomain.SimplyConnectedCase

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


def wedge (d : ℕ) :=
  (attach (coords d)).comp (coords d) -
    ((ContinuousLinearMap.smulRightL ℝ (Space d) (Ops d)).flip (1:Ops d)).comp
      (innerSL ℝ (E := Space d))

lemma wedge_value (u v : V) : wedge d u v = coords d u * coords d v - ⟪u,v⟫ • (1:Ops d) := rfl

lemma wedge_zero (u : V) : wedge d u u = 0 := by
  rw [wedge_value,cliff_sq (axes_frame d),real_inner_self_eq_norm_sq,sub_self]

def skew (p : V) (w : ℝ → ℝ) (y : V) :=
  wedge d (w (‖y-p‖^2) • (y-p))

lemma wedge_sum (u : V) : ∑ i, ⟪u,axes d i⟫ • wedge d u (axes d i) = 0 := by
  simp_rw [← map_smul,← map_sum,real_inner_comm _ u]
  have h := (axes d).sum_repr u
  simp only [OrthonormalBasis.repr_apply_apply] at h
  rw [h,wedge_zero]

lemma skew_div (p : V) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) (y : V) :
    ballDiv (skew p w) y = 0 := by
  have hi : HasFDerivAt (fun y => y-p) (ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const p
  let u := y-p
  have hh := ((hw.differentiable one_ne_zero (‖u‖^2)).hasDerivAt.comp_hasFDerivAt y hi.norm_sq)
  let b := 2*deriv w (‖u‖^2)
  have hl : HasFDerivAt (fun z => w (‖z-p‖^2)) (b • innerSL ℝ u) y := by
      refine hh.congr_fderiv ?_
      ext v : 1
      change deriv w (‖u‖^2) * (2 • ⟪u,v⟫) = b * ⟪u,v⟫
      rw [two_smul];unfold b;ring
  have ht := (wedge d).hasFDerivAt.comp y (hl.fun_smul hi)
  have hv (v : V) : fderiv ℝ (skew p w) y v v = b • (⟪u,v⟫ • wedge d u v) := by
    change fderiv ℝ (⇑(wedge d) ∘ (fun i => w (‖i-p‖^2) • (i-p))) y v v = _
    rw [ht.fderiv]
    simp only [ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply,map_add,map_smul,add_apply,smul_apply,wedge_zero,smul_zero,zero_add,ContinuousLinearMap.smulRight_apply,
      innerSL_apply_apply,smul_eq_mul,smul_smul,u]
  unfold ballDiv
  simp_rw [← EuclideanSpace.basisFun_apply]
  change (∑ i, fderiv ℝ (skew p w) y (axes d i) (axes d i)) = 0
  simp_rw [hv,← Finset.smul_sum,wedge_sum,smul_zero]

lemma skew_integral (D : SmoothDomain d) (p : V) {w : ℝ → ℝ} (hw : ContDiff ℝ 1 w) :
    (∫ y, w (‖y-p‖^2) • wedge d (y-p) (D.normal y) ∂D.surfaceMeasure) = 0 := by
  have hh : ContDiff ℝ 1 (fun y => y-p) := contDiff_id.sub contDiff_const
  have hW : ContDiff ℝ 1 (wedge d : V → V →L[ℝ] Ops d) := by
    have hh' (E B : Type) [NormedAddCommGroup E] [NormedSpace ℝ E]
        [NormedAddCommGroup B] [NormedSpace ℝ B] (A : E →L[ℝ] B) : ContDiff ℝ 1 A :=
      A.contDiff
    exact hh' V (V →L[ℝ] Ops d) (wedge d)
  have hs : ContDiff ℝ 1 (skew p w) :=
    hW.comp ((hw.comp (hh.norm_sq ℝ)).fun_smul hh)
  have he (y : V) : w (‖y-p‖^2) • wedge d (y-p) (D.normal y) = skew p w y (D.normal y) := by
    rw [skew,map_smul,smul_apply]
  simp_rw [he]
  rw [← integral_inner_ballDiv D isOpen_univ (subset_univ _) hs.contDiffOn]
  simp only [skew_div p hw,integral_zero]


end Szego.Geometry.Jump
