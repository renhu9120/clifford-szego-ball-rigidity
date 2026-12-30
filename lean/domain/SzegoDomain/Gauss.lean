import SzegoDomain.Excision

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Scalar normal component of the unnormalised Cauchy kernel. -/
def radialForm (z y : V) : V →L[ℝ] ℝ :=
  (‖y-z‖^d)⁻¹ • (innerSL ℝ (y-z))

lemma radialForm_smooth {z y : V} (hy : y ≠ z) :
    ContDiffAt ℝ 1 (radialForm z) y := by
  have hsub : ContDiffAt ℝ 1 (fun x => x-z) y := contDiffAt_id.sub contDiffAt_const
  have h : ContDiffAt ℝ 1 (fun x => ‖x-z‖^d) y :=
    (hsub.norm ℝ (sub_ne_zero.mpr hy)).pow _
  exact (h.inv (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))).smul
    ((innerSL ℝ (E := V)).contDiff.contDiffAt.comp y hsub)

lemma radialForm_div (hd : 0 < d) {z y : V} (hy : y ≠ z) :
    ballDiv (radialForm z) y = 0 := by
  have hsub := (hasFDerivAt_id (𝕜 := ℝ) y).sub_const z
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have ht := (inv_root_power hn hd).comp_hasFDerivAt y hsub.norm_sq
  have hr : HasFDerivAt (fun w => (‖w-z‖^d)⁻¹)
      ((-(d : ℝ)/(2 * ‖y-z‖^(d+2))) • (2 • (innerSL ℝ (y-z)))) y := by
    simpa only [Function.comp_def, id_eq, Real.sqrt_sq (norm_nonneg _),
      ContinuousLinearMap.comp_id] using ht
  have hlin : HasFDerivAt (fun t => innerSL ℝ (t-z)) (innerSL ℝ) y := by
    simpa only [Function.comp_def, id_eq, ContinuousLinearMap.comp_id] using
      ((innerSL ℝ (E := V)).hasFDerivAt.comp y hsub)
  have e (i : Fin d) : fderiv ℝ (radialForm z) y (EuclideanSpace.single i 1)
      (EuclideanSpace.single i 1) =
      (‖y-z‖^d)⁻¹ + (-(d : ℝ)/‖y-z‖^(d+2)) * ((y-z) i)^2 := by
    rw [show fderiv ℝ (radialForm z) y = _ from (hr.fun_smul hlin).fderiv]
    let e : V := EuclideanSpace.single i 1
    change (‖y-z‖^d)⁻¹ * ⟪e,e⟫ + (-(d : ℝ)/(2*‖y-z‖^(d+2)) *
      (2 • ⟪y-z,e⟫)) * ⟪y-z,e⟫ = _
    simp [e,EuclideanSpace.inner_single_right]
    ring
  unfold ballDiv
  simp_rw [e]
  rw [Finset.sum_add_distrib, Finset.sum_const, Finset.card_univ, Fintype.card_fin,
    ← Finset.mul_sum, ← EuclideanSpace.real_norm_sq_eq, nsmul_eq_mul,pow_add]
  field_simp
  ring

lemma radialForm_sphere (hd : 0 < d) (z : V) {r : ℝ} (hr : 0 < r) :
    sphereFlux (fun u => radialForm z (z+u)) r = sphereArea d := by
  have h (w : unitSphere d) :
      r^(d-1) • radialForm z (z + r • (w : V)) w = (1 : ℝ) := by
    rw [radialForm,add_sub_cancel_left,norm_smul_coe_unitSphere hr.le]
    simp only [smul_apply, innerSL_apply_apply,real_inner_smul_left,
      real_inner_self_eq_norm_sq,norm_coe_unitSphere,one_pow,mul_one,smul_eq_mul]
    have hpow : r^(d-1)*r = r^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    field_simp
    linarith
  unfold sphereFlux sphereArea
  simp_rw [h]
  rw [integral_const,smul_eq_mul,mul_one]

theorem gauss_off_domain (D : SmoothDomain d) (hd : 0 < d) :
    GaussOff D.inner D.surfaceMeasure D.normal (sphereArea d) d := by
  classical
  intro z hz
  rw [D.frontier_inner] at hz
  have hn (y) (hy : y ∈ D.boundary) : y ≠ z := fun e => hz (e ▸ hy)
  have hc : ContinuousOn (fun y => radialForm z y (D.normal y)) D.boundary := by
    exact (show ContinuousOn (radialForm z) D.boundary from
      fun y hy => (radialForm_smooth (hn y hy)).continuousAt.continuousWithinAt).clm_apply
      (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  have e : (fun y => flux D.normal z y d) = fun y => -radialForm z y (D.normal y) := by
    funext y
    rw [flux,radialForm,smul_apply,innerSL_apply_apply,smul_eq_mul,
      ← neg_sub y z,inner_neg_right,norm_neg, real_inner_comm]
    ring
  rw [e]
  refine ⟨(D.integrable_of_continuousOn hc).neg,?_⟩
  rw [integral_neg]
  by_cases h : z ∈ D.inner
  · obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds h)
    rw [ite_eq_left h,excision D hd hr hb (F := radialForm z) (fun _ hn => radialForm_smooth hn) (fun _ he => radialForm_div hd he),
        radialForm_sphere hd z hr]
  · have he : z ∉ closure D.inner := by
      intro hcl
      exact hz (by rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hcl,h⟩)
    have sub : {y | D.ρ y ≤ 0} ⊆ ({z}ᶜ : Set V) := by
      rw [← D.closure_inner]
      exact fun y hy hyz => he ((show y = z from hyz) ▸ hy)
    have cs : ContDiffOn ℝ 1 (radialForm z) ({z}ᶜ : Set V) :=
      fun _ hy => (radialForm_smooth hy).contDiffWithinAt
    rw [ite_eq_right h, ← integral_inner_ballDiv D isOpen_compl_singleton sub cs]
    have eq : EqOn (ballDiv (radialForm z)) (fun _ => 0) D.inner :=
      fun y hy => radialForm_div hd (fun h' => h (h' ▸ hy))
    rw [setIntegral_congr_fun D.isOpen_inner.measurableSet eq,integral_zero,neg_zero]

end Szego.Geometry
