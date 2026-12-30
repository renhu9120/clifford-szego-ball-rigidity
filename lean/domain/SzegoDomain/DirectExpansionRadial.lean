import SzegoDomain.DirectExpansionUniform

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def radiusPower (a : W) (r : ℝ) (x : W) := (‖x-a‖^2)^r

lemma radius_deriv (hx : x ≠ a) (r : ℝ) :
    HasFDerivAt (radiusPower a r)
      ((2*r * radiusPower a (r-1) x) • innerSL ℝ (x-a)) x := by
  have h := (((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a).norm_sq).rpow_const
    (p := r) (Or.inl (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))))
  refine h.congr_fderiv ?_
  ext v : 1
  simp only [radiusPower,id_eq,two_smul,add_apply,smul_apply,smul_eq_mul,
    ContinuousLinearMap.comp_apply,ContinuousLinearMap.id_apply]
  ring

lemma radius_pd (hx : x ≠ a) (r : ℝ) (v : W) :
    pd v (radiusPower a r) x =
      2*r * radiusPower a (r-1) x * ⟪x-a,v⟫ := by
  rw [pd,(radius_deriv hx r).fderiv,smul_apply,smul_eq_mul,innerSL_apply_apply]

lemma radius_pd_deriv (hx : x ≠ a) (r : ℝ) (v : W) :
    DifferentiableAt ℝ (pd v (radiusPower a r)) x ∧
    pd v (pd v (radiusPower a r)) x =
      4*r*(r-1)*radiusPower a (r-1-1) x*⟪x-a,v⟫^2 +
        2*r * radiusPower a (r-1) x * ‖v‖^2 := by
  have he : pd v (radiusPower a r) =ᶠ[𝓝 x] fun y =>
      2*r * radiusPower a (r-1) y * ⟪y-a,v⟫ :=
    (eventually_ne_nhds hx).mono fun _ hy => radius_pd hy r v
  have hi : HasFDerivAt (fun y => ⟪y-a,v⟫) (innerSL ℝ v) x := by
    have hh := (innerSL ℝ v).hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a)
    simpa only [Function.comp_def,innerSL_apply_apply,real_inner_comm v,id_eq,
      ContinuousLinearMap.comp_id] using hh
  have hd := (((radius_deriv hx (r-1)).const_mul (2*r)).fun_mul hi).congr_of_eventuallyEq he
  refine ⟨hd.differentiableAt,?_⟩
  rw [pd,hd.fderiv]
  simp only [add_apply,smul_apply,smul_eq_mul,innerSL_apply_apply,real_inner_self_eq_norm_sq]
  ring

lemma radius_lap (hx : x ≠ a) (r : ℝ) :
    lap (axes (n+1)) (radiusPower a r) x =
      (2*r * (2*r+(n:ℝ)-1))*radiusPower a (r-1) x := by
  unfold lap
  simp only [fun v => (radius_pd_deriv hx r v).2,(axes (n+1)).orthonormal.1,
    one_pow,mul_one,Finset.sum_add_distrib,← Finset.mul_sum,
    OrthonormalBasis.sum_sq_inner_left,Finset.sum_const,Finset.card_univ,
    Fintype.card_fin,nsmul_eq_mul]
  have ht : radiusPower a (r-1-1) x * ‖x-a‖^2 = radiusPower a (r-1) x := by
    unfold radiusPower
    rw [Real.rpow_sub_one (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))),
      div_mul_cancel₀ _ (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)))]
  rw [mul_assoc _ (radiusPower _ _ _),ht]
  push_cast
  ring


end Szego.Geometry.Para.Direct
