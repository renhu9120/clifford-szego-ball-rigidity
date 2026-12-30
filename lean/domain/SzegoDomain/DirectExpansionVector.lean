import SzegoDomain.DirectExpansionRadial

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def rayField (a : W) (r : ℝ) (x : W) := radiusPower a r x • (x-a)

lemma ray_pd (hx : x ≠ a) (r : ℝ) (v : W) :
    pd v (rayField a r) x =
      pd v (radiusPower a r) x • (x-a) + radiusPower a r x • v := by
  have he : HasFDerivAt (fun y => y-a) (ContinuousLinearMap.id ℝ W) x :=
    (hasFDerivAt_id x).sub_const a
  unfold rayField
  rw [pd_smul (radius_deriv hx r).differentiableAt he.differentiableAt]
  rw [show pd v (fun y => y-a) x = v from DFunLike.congr_fun he.fderiv v]

lemma ray_pd_two (hx : x ≠ a) (r : ℝ) (v : W) :
    pd v (pd v (rayField a r)) x =
      pd v (pd v (radiusPower a r)) x • (x-a) +
      (pd v (radiusPower a r) x • v + pd v (radiusPower a r) x • v) := by
  have he : HasFDerivAt (fun y => y-a) (ContinuousLinearMap.id ℝ W) x :=
    (hasFDerivAt_id x).sub_const a
  have h := (radius_pd_deriv hx r v).1.hasFDerivAt
  have h' := (radius_deriv hx r).differentiableAt.hasFDerivAt
  have hr := ((h.fun_smul he).fun_add (h'.smul_const v)).congr_of_eventuallyEq
    (show pd v (rayField a r) =ᶠ[𝓝 x] _ from
      (eventually_ne_nhds hx).mono fun _ hy => ray_pd hy r v)
  rw [pd,hr.fderiv,add_apply,add_apply,smul_apply,ContinuousLinearMap.id_apply,
    ContinuousLinearMap.smulRight_apply,ContinuousLinearMap.smulRight_apply]
  unfold pd
  abel

lemma radius_gradient (hx : x ≠ a) (r : ℝ) :
    (∑ i, pd (axes (n+1) i) (radiusPower a r) x • axes (n+1) i) =
      (2*r*radiusPower a (r-1) x) • (x-a) := by
  simp only [radius_pd hx,← smul_smul,← Finset.smul_sum]
  have hh := (axes (n+1)).sum_repr (x-a)
  simp only [OrthonormalBasis.repr_apply_apply] at hh
  simp_rw [real_inner_comm (x-a)] at hh
  rw [hh]

theorem ray_lap (hx : x ≠ a) (r : ℝ) :
    lap (axes (n+1)) (rayField a r) x =
      ((2*r*(2*r+(n:ℝ)+1))*radiusPower a (r-1) x) • (x-a) := by
  unfold lap
  simp only [ray_pd_two hx,Finset.sum_add_distrib,← Finset.sum_smul,radius_gradient hx]
  rw [← lap,radius_lap hx,← add_smul,← add_smul]
  congr 1
  ring

lemma ray_reg (hx : x ≠ a) (r : ℝ) : ContDiffAt ℝ 2 (rayField a r) x := by
  have h : ContDiffAt ℝ 2 (fun y => y-a) x := contDiffAt_id.sub contDiffAt_const
  exact ((h.norm_sq ℝ).rpow_const_of_ne (p := r) (pow_ne_zero 2
    (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))).smul h


end Szego.Geometry.Para.Direct
