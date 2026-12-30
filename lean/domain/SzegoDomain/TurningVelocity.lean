import SzegoDomain.TurningTriangle

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma log_deriv {L : ℝ → ℂ} {w : ℂ}
    (hc : ContinuousAt L t) (he : ∀ᶠ s in 𝓝 t, Complex.exp (L s) = g s)
    (hd : HasDerivAt g w t) : HasDerivAt L (w / g t) t := by
  have ht := he.self_of_nhds
  have hn : g t ≠ 0 := ht ▸ Complex.exp_ne_zero _
  have hm : g t / g t ∈ Complex.slitPlane := (div_self hn).symm ▸ Complex.one_mem_slitPlane
  have hg := ((hd.div_const (g t)).clog_real hm).add_const (L t)
  rw [div_self hn,div_one] at hg
  refine hg.congr_of_eventuallyEq ?_
  have hl : Tendsto (fun s => (L s-L t).im) (𝓝 t) (𝓝 0) := by
    simpa only [sub_self,Complex.zero_im,Function.comp_def] using
      (Complex.continuous_im.tendsto _).comp (hc.tendsto.sub (tendsto_const_nhds (x := L t)))
  filter_upwards [he,hl.eventually (Ioo_mem_nhds (neg_lt_zero.mpr Real.pi_pos) Real.pi_pos)]
    with s hs hm
  rw [← hs,← ht,← Complex.exp_sub,Complex.log_exp hm.1 hm.2.le,sub_add_cancel]

lemma angular_velocity {L : ℝ → ℂ} {w : ℂ} {c : ℝ → ℝ}
    (hc : ContinuousAt L t) (he : ∀ᶠ s in 𝓝 t, Complex.exp (L s) = c s • g s)
    (hd : HasDerivAt g w t) (hk : DifferentiableAt ℝ c t) :
    HasDerivAt (fun s => (L s).im) (w / g t).im t := by
  have ht := he.self_of_nhds
  rw [Complex.real_smul] at ht
  have hu : (c t : ℂ) * g t ≠ 0 := ht ▸ Complex.exp_ne_zero _
  obtain ⟨ha,hb⟩ := mul_ne_zero_iff.mp hu
  have hm := log_deriv (g := fun s => (c s:ℂ) * g s) hc
    (he.mono fun s hs => hs.trans Complex.real_smul) (hk.hasDerivAt.ofReal_comp.fun_mul hd)
  rw [show (((deriv c t : ℝ) : ℂ) * g t + (c t:ℂ) * w) / ((c t:ℂ) * g t) =
    ((deriv c t / c t : ℝ) : ℂ) + w / g t by rw [Complex.ofReal_div];field_simp] at hm
  have hh := Complex.imCLM.hasFDerivAt.comp_hasDerivAt t hm
  simpa only [Function.comp_def,Complex.imCLM_apply,Complex.add_im,Complex.ofReal_im,zero_add] using hh

lemma angle_integral {L : ℝ → ℂ} {w : ℝ → ℂ} {c h : ℝ → ℝ} (ht : 0 < T)
    (hc : ContinuousOn L (Icc 0 T))
    (he : ∀ t ∈ Ioo 0 T, Complex.exp (L t) = c t • g t)
    (hk : ∀ t ∈ Ioo 0 T, DifferentiableAt ℝ c t)
    (hd : ∀ t ∈ Ioo 0 T, HasDerivAt g (w t) t)
    (hh : ∀ t ∈ Ioo 0 T, (w t / g t).im = h t)
    (hi : IntervalIntegrable h volume 0 T) :
    (∫ s in (0:ℝ)..T, h s) = (L T).im-(L 0).im := by
  refine intervalIntegral.integral_eq_sub_of_hasDerivAt_of_le ht.le
    (f := fun s => (L s).im) (Complex.continuous_im.comp_continuousOn hc) ?_ hi
  intro s hs
  rw [← hh s hs]
  exact angular_velocity (hc.continuousAt (Icc_mem_nhds hs.1 hs.2))
    (eventually_of_mem (isOpen_Ioo.mem_nhds hs) he) (hd s hs) (hk s hs)


end Szego.Geometry.Para.Plane.Turning
