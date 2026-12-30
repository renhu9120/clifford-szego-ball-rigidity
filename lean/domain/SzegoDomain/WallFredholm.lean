import SzegoDomain.WallFredholmUnit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Fredholm
open Szego.Model KS.Weak
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d}
variable {u v : WallMap D} {K : Family d} {t : ℝ}


open Jump

def asLp (D : SmoothDomain d) (u : WallMap D) : OperatorWall D :=
  (wall_l2 D (zeroOff_cont D u)).toLp _

lemma asLp_ae (D : SmoothDomain d) (u : WallMap D) :
    (asLp D u : V → Ops d) =ᶠ[ae D.surfaceMeasure] zeroOff D u :=
  (wall_l2 D (zeroOff_cont D u)).coeFn_toLp

lemma asLp_injective (D : SmoothDomain d) (hd : 2 ≤ d) : Function.Injective (asLp D) := by
  intro u v he
  have h : zeroOff D u =ᶠ[ae D.surfaceMeasure] zeroOff D v := by
    refine (asLp_ae D u).symm.trans ?_
    rw [he];exact asLp_ae D v
  ext p : 1
  exact (zeroOff_on u p.property).symm.trans ((wall_ext D hd (zeroOff_cont D u)
    (zeroOff_cont D v) h p.property).trans (zeroOff_on v p.property))

set_option synthInstance.maxHeartbeats 120000
lemma compatibility (D : SmoothDomain d) (hd : 2 ≤ d) (u : WallMap D) :
    asLp D ((ContinuousLinearMap.id ℝ (WallMap D) + defect D hd) u) =
      (ContinuousLinearMap.id ℝ (OperatorWall D) + defectMap D hd) (asLp D u) := by
  let w := asLp D u
  have he : (defectMap D hd w : V → Ops d) =ᶠ[ae D.surfaceMeasure] zeroOff D (defect D hd u) := by
    filter_upwards [D.ae_mem_boundary,Lp.coeFn_smul (sphereArea d)⁻¹ (wallK D hd w),
      wallK_ae D hd w] with y hy hv hw
    rw [zeroOff_on _ hy,defect_value,defectMap,smul_apply,hv,Pi.smul_apply,hw]
    exact congrArg ((sphereArea d)⁻¹ • ·) (integral_congr_ae
      ((asLp_ae D u).mono fun z hz => congrArg (kernelSum D 0 y z * ·) hz))
  rw [add_apply,add_apply,ContinuousLinearMap.id_apply,ContinuousLinearMap.id_apply]
  apply Lp.ext
  filter_upwards [D.ae_mem_boundary,asLp_ae D (u + defect D hd u),asLp_ae D u,he,
    Lp.coeFn_add w (defectMap D hd w)] with y hy h₁ h₂ h₃ h₄
  change _ = (w + defectMap D hd w : OperatorWall D) y
  rw [h₁,h₄,Pi.add_apply,h₃,show w y = _ from h₂,zeroOff_on _ hy,
    ContinuousMap.add_apply,zeroOff_on _ hy,zeroOff_on _ hy]

theorem wall_injective (D : SmoothDomain d) (hd : 2 ≤ d) :
    Function.Injective (ContinuousLinearMap.id ℝ (WallMap D) + defect D hd) := by
  intro u v he
  apply asLp_injective D hd
  apply ks_injective D hd
  rw [← compatibility,← compatibility,he]

theorem wall_unit (D : SmoothDomain d) (hd : 2 ≤ d) :
    IsUnit (ContinuousLinearMap.id ℝ (WallMap D) + defect D hd) :=
  unit_of_compact (defect_compact D hd) (wall_injective D hd)

theorem wall_bijective (D : SmoothDomain d) (hd : 2 ≤ d) :
    Function.Bijective (ContinuousLinearMap.id ℝ (WallMap D) + defect D hd) :=
  by
    refine ⟨wall_injective D hd,fun y => ?_⟩
    obtain ⟨S,hS⟩ := (wall_unit D hd).exists_right_inv
    exact ⟨S y,DFunLike.congr_fun hS y⟩

/-- The solution operator on continuous boundary data. -/
def solve (D : SmoothDomain d) (hd : 2 ≤ d) : EndSp (WallMap D) :=
  Ring.inverse (ContinuousLinearMap.id ℝ (WallMap D) + defect D hd)

theorem solve_equation (D : SmoothDomain d) (hd : 2 ≤ d) (f : WallMap D) :
    (∀ x : D.boundary, solve D hd f x + (sphereArea d)⁻¹ •
      integralOp D 0 (zeroOff D (solve D hd f)) x = f x) ∧
    ‖solve D hd f‖ ≤ ‖solve D hd‖ * ‖f‖ := by
  refine ⟨fun x => ?_,(solve D hd).le_opNorm f⟩
  have hh := DFunLike.congr_fun (Ring.mul_inverse_cancel _ (wall_unit D hd)) f
  change (ContinuousLinearMap.id ℝ (WallMap D) + defect D hd) (solve D hd f) = f at hh
  rw [add_apply,ContinuousLinearMap.id_apply] at hh
  rw [← defect_value]
  exact DFunLike.congr_fun hh x


end Szego.Geometry.KS.Fredholm
