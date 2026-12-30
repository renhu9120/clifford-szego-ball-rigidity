import SzegoDomain.ArcMeasureRatio
import SzegoDomain.TurningIntegral

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


open Turning
variable {a : Space 2}

lemma chord_tips (hg : ℝ → ℂ) (hT : 0 < T) (hp : Function.Periodic hg T) :
    chord T hg (0,T) = -chord T hg (0,0) := by
  rw [chord_right hp (show (0,T).2 ≠ (0,T).1 from hT.ne'),chord_diag hT]
  simp only [sub_zero,sub_self,dslope_same,neg_smul]

lemma principal_angle {u : ℝ → ℂ} (hT : 0 < T) (hc : Continuous u)
    (hm : ∀ t ∈ Ioo 0 T, 0 ≤ (u t).re) (hn : ∀ t ∈ Icc 0 T, u t ≠ 0)
    (he : u T = -u 0) :
    (∀ t ∈ Icc 0 T, u t ∈ Complex.slitPlane) ∧
      |(Complex.log (u T)).im - (Complex.log (u 0)).im| = Real.pi := by
  have hh : Icc 0 T ⊆ {t | 0 ≤ (u t).re} := by
    rw [← closure_Ioo hT.ne]
    exact closure_minimal (fun t ht => hm t ht) (isClosed_le continuous_const (Complex.continuous_re.comp hc))
  have hs (t) (ht : t ∈ Icc 0 T) : u t ∈ Complex.slitPlane := by
    rw [Complex.mem_slitPlane_iff]
    rcases (show 0 ≤ (u t).re from hh ht).eq_or_lt with h|h
    · exact Or.inr (fun hi => hn t ht (Complex.ext h.symm hi))
    · exact Or.inl h
  have h₀ : 0 ≤ (u 0).re := hh ⟨le_rfl,hT.le⟩
  have h₁ : 0 ≤ (u T).re := hh ⟨hT.le,le_rfl⟩
  rw [he,Complex.neg_re] at h₁
  have h₂ : (u 0).im ≠ 0 :=
    (Complex.mem_slitPlane_iff.mp (hs 0 ⟨le_rfl,hT.le⟩)).resolve_left (by linarith)
  refine ⟨hs,?_⟩
  rw [Complex.log_im,Complex.log_im,he]
  rcases lt_or_gt_of_ne h₂ with h|h
  · rw [Complex.arg_neg_eq_arg_add_pi_of_im_neg h,add_sub_cancel_left,
      abs_of_pos Real.pi_pos]
  · rw [Complex.arg_neg_eq_arg_sub_pi_of_im_pos h,sub_right_comm,sub_self,zero_sub,abs_neg,
      abs_of_pos Real.pi_pos]

lemma arc_support (a x y : E) (hm : ‖y-a‖ ≤ ‖x-a‖) :
    0 ≤ ((point.symm y - point.symm x) * conj (point.symm (a-x))).re := by
  rw [← map_sub,← Complex.inner,LinearIsometryEquiv.inner_map_map]
  have hh := norm_sub_sq_real (a-x) (y-x)
  rw [sub_sub_sub_cancel_right,norm_sub_rev a y,norm_sub_rev a x] at hh
  nlinarith [sq_nonneg ‖y-x‖,norm_nonneg (y-a)]

theorem Orbit.angle_extreme (h : Orbit Ω γ) (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (ha : a ≠ γ 0) (hm : ∀ t, ‖γ t-a‖ ≤ ‖γ 0-a‖) :
    |∫ t in (0:ℝ)..T, flux Ω.normal (γ 0) (γ t) 2| = Real.pi := by
  let b := conj (point.symm (a-γ 0))
  have hb : b ≠ 0 := by
    unfold b
    rw [map_ne_zero_iff _ (starRingEnd ℂ).injective,map_ne_zero_iff _ point.symm.injective]
    exact sub_ne_zero.mpr ha
  let u (t : ℝ) := chord T (path γ) (0,t) * b
  have hp' : Function.Periodic (path γ) T := hp.comp point.symm
  have hi' : InjOn (path γ) (Ico 0 T) := fun _ hx _ hy he => hi hx hy (point.symm.injective he)
  have hc : Continuous u := ((chord_cont (path_smooth h) hT hp').comp
    (continuous_const.prodMk continuous_id)).mul continuous_const
  have hu (t : ℝ) (ht : t ∈ Ioo 0 T) : 0 ≤ (u t).re := by
    unfold u
    rw [(chord_edge hT hp' ht).1,smul_mul_assoc,Complex.smul_re,smul_eq_mul]
    exact mul_nonneg (mul_nonneg (inv_nonneg.mpr (sub_nonneg.mpr ht.2.le))
      (inv_nonneg.mpr ht.1.le)) (arc_support _ _ _ (hm t))
  have hn (t) (ht : t ∈ Icc 0 T) : u t ≠ 0 :=
    mul_ne_zero (chord_ne hT hp' hi' (path_regular h) _
      ⟨⟨⟨le_rfl,hT.le⟩,ht⟩,ht.1⟩) hb
  have hh : u T = -u 0 := by unfold u; rw [chord_tips _ hT hp',neg_mul]
  obtain ⟨hs,he⟩ := principal_angle hT hc hu hn hh
  let L (t) := Complex.log (u t) - Complex.log b
  have hl : ContinuousOn L (Icc 0 T) := (hc.continuousOn.clog hs).sub continuousOn_const
  have hw (t : ℝ) (ht : t ∈ Ioo 0 T) :
      Complex.exp (L t) = ((T-t)⁻¹*t⁻¹) • (path γ t-path γ 0) := by
    unfold L
    rw [Complex.exp_sub,Complex.exp_log (hn _ (Ioo_subset_Icc_self ht)),Complex.exp_log hb]
    unfold u
    rw [mul_div_cancel_right₀ _ hb,(chord_edge hT hp' ht).1]
  have hv := angle_integral hT (g := fun t => path γ t - path γ 0) (w := deriv (path γ))
    (c := fun t => (T-t)⁻¹*t⁻¹) (h := fun t => -flux Ω.normal (γ 0) (γ t) 2)
    hl hw (fun _ ht => edge_scale ht)
    (fun t _ => (((path_smooth h).differentiable (by simp) t).hasDerivAt).sub_const _)
    (fun t _ => angular_flux h t) (flux_integrable h 0 T).neg
  rw [intervalIntegral.integral_neg] at hv
  rw [← abs_neg, hv]
  unfold L
  rwa [Complex.sub_im,Complex.sub_im,sub_sub_sub_cancel_right]


end Szego.Geometry.Para.Plane.Flow
