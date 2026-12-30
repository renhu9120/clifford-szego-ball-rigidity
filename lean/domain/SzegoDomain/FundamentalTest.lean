import SzegoDomain.ScalarStokes

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma volume_pair_int (hd : 0 < d) {ψ : V → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (a : V) :
    Integrable (fun x => testGradient ψ x * cauchy (coords d) d x a) := by
  obtain ⟨b,hi,h⟩ := kernel_support_bound hd (testGradient_cont hs) (testGradient_compact hc)
    (isCompact_singleton (x := a))
  have hm : Measurable (fun x : V => cauchy (coords d) d x a) := by
    have hsub : Continuous (fun x : V => a-x) := continuous_const.sub continuous_id
    exact ((hsub.norm.pow d).measurable.inv).smul ((coords d).continuous.comp hsub).measurable
  exact ((integrable_comp_sub_left b a).mpr hi).mono'
    (((testGradient_cont hs).measurable.mul hm).aestronglyMeasurable)
    (Eventually.of_forall (h a (mem_singleton _)))

lemma sphere_test_limit {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (a : V) :
    Tendsto (fun t : ℝ => ∫ w : unitSphere d, ψ (a + t • (w : V)) • (1 : Ops d) ∂sphereMeasure d)
      (𝓝[>] 0) (𝓝 (sphereArea d • (ψ a • (1 : Ops d)))) := by
  obtain ⟨C,hC⟩ := hc.exists_bound_of_continuous hs.continuous
  have he : sphereArea d • (ψ a • (1 : Ops d)) =
      ∫ _w : unitSphere d, ψ a • (1 : Ops d) ∂sphereMeasure d := by rw [integral_const]
  rw [he]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C * ‖(1 : Ops d)‖)
    ?_ ?_ (integrable_const _) ?_
  · filter_upwards with t
    have h : Continuous (fun w : unitSphere d => ψ (a + t • (w : V)) • (1 : Ops d)) := by
      have := hs.continuous
      fun_prop
    exact h.aestronglyMeasurable
  · filter_upwards with t
    filter_upwards with w
    rw [norm_smul]
    exact mul_le_mul_of_nonneg_right (hC _) (norm_nonneg _)
  · filter_upwards with w
    have h : Continuous (fun t : ℝ => ψ (a + t • (w : V)) • (1 : Ops d)) := by
      have := hs.continuous
      fun_prop
    simpa using (h.continuousWithinAt (x := 0) (s := Ioi 0)).tendsto

lemma annulus_test_limit (hd : 0 < d) (a : V) (R : ℝ)
    {g : V → Ops d} (hi : Integrable g) (hz : ∀ x ∉ ball a R, g x = 0) :
    Tendsto (fun t : ℝ => ∫ x in {x | t < ‖x-a‖ ∧ ‖x-a‖ < R}, g x)
      (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
  let S := fun t => {x : V | t < ‖x-a‖ ∧ ‖x-a‖ < R}
  have hm (t) : MeasurableSet (S t) := by
    have h : Continuous (fun x => ‖x-a‖) := (continuous_id.sub continuous_const).norm
    exact (isOpen_lt continuous_const h).measurableSet.inter (isOpen_lt h continuous_const).measurableSet
  have : Nonempty (Fin d) := ⟨⟨0,hd⟩⟩
  have hn : ∀ᵐ x ∂(volume : Measure V), x ≠ a := by
    rw [ae_iff]
    simp
  have hlim : Tendsto (fun t : ℝ => ∫ x, (S t).indicator g x)
      (𝓝[>] 0) (𝓝 (∫ x, g x)) := by
    refine tendsto_integral_filter_of_dominated_convergence (fun x => ‖g x‖)
      (Eventually.of_forall fun t => (hi.indicator (hm t)).aestronglyMeasurable) ?_ hi.norm ?_
    · filter_upwards with t
      filter_upwards with x
      by_cases h : x ∈ S t
      · rw [indicator_of_mem h]
      · rw [indicator_of_notMem h,norm_zero];exact norm_nonneg _
    · filter_upwards [hn] with x hx
      apply tendsto_const_nhds.congr'
      filter_upwards [mem_nhdsWithin_of_mem_nhds (gt_mem_nhds
        (norm_pos_iff.mpr (sub_ne_zero.mpr hx)))] with t ht
      by_cases h : x ∈ ball a R
      · rw [mem_ball,dist_eq_norm] at h
        exact (indicator_of_mem (show x ∈ S t from ⟨ht,h⟩) g).symm
      · simp [indicator,hz x h]
  simpa only [integral_indicator (hm _),S] using hlim

theorem fundamental_test (hd : 0 < d) {ψ : V → ℝ}
    (hs : ContDiff ℝ ∞ ψ) (hc : HasCompactSupport ψ) (a : V) :
    (∫ x, testGradient ψ x * cauchy (coords d) d x a) = sphereArea d • (ψ a • (1 : Ops d)) := by
  obtain ⟨R₀,hR₀⟩ := hc.isCompact.isBounded.subset_ball a
  let R := max 1 R₀
  have hR : 0 < R := lt_of_lt_of_le zero_lt_one (le_max_left _ _)
  have ht : tsupport ψ ⊆ ball a R := hR₀.trans (ball_subset_ball (le_max_right _ _))
  have hz (x) (hx : x ∉ ball a R) : testGradient ψ x * cauchy (coords d) d x a = 0 := by
    have h : fderiv ℝ ψ x = 0 :=
      Function.support_subset_iff'.mp (subset_closure.trans
        ((tsupport_fderiv_subset ℝ).trans ht)) x hx
    simp [testGradient,gradient,h]
  have hl := annulus_test_limit hd a R (volume_pair_int hd hs hc a) hz
  have he : sphereFlux (fun x => scalarForm ψ a (a+x)) R = 0 := by
    rw [scalarForm_flux hd _ _ hR]
    apply integral_eq_zero_of_ae
    filter_upwards with w
    have hn : a + R • (w : V) ∉ ball a R := by
      rw [mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul_coe_unitSphere hR.le]
      exact lt_irrefl _
    rw [Function.support_subset_iff'.mp (subset_closure.trans ht) _ hn,zero_smul,Pi.zero_apply]
  apply tendsto_nhds_unique hl
  apply (sphere_test_limit hs hc a).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hR)] with t hp hlt
  have hpos : 0 < t := hp
  let S := {x : V | t < ‖x-a‖ ∧ ‖x-a‖ < R}
  have hn (x : V) (h : t ≤ ‖x-a‖) : x ≠ a :=
    sub_ne_zero.mp (norm_pos_iff.mp (hpos.trans_le h))
  have hf : ContDiffOn ℝ 1 (scalarForm ψ a) {a}ᶜ :=
    fun _ hy => (scalarForm_smooth hs hy).contDiffWithinAt
  have H := integral_annulus_ballDiv_center hd isOpen_compl_singleton hf a hpos
    (show t < R from hlt) (fun x hx => hn x hx.1)
  have hcont : Continuous (fun x => ‖x-a‖) := (continuous_id.sub continuous_const).norm
  have hS : MeasurableSet S :=
    (isOpen_lt continuous_const hcont).measurableSet.inter (isOpen_lt hcont continuous_const).measurableSet
  have eq : EqOn (ballDiv (scalarForm ψ a))
      (fun x => -(testGradient ψ x * cauchy (coords d) d x a)) S :=
    fun x hx => scalarForm_div hd hs (hn x hx.1.le)
  rw [setIntegral_congr_fun hS eq,integral_neg,he,zero_sub,neg_inj,scalarForm_flux hd _ _ hpos] at H
  exact H.symm

end Szego.Geometry
