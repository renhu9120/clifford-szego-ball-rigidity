import Szego.Cauchy

/-! The Newton potential outside the enclosing ball is determined by the
exterior Cauchy moments. No continuation across a boundary component. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

def ray (a p : E) (t : ℝ) := a + t • (p-a)

@[simp] lemma ray_one (a p : E) : ray a p 1 = p := by simp [ray]

lemma ray_cont (a p : E) : Continuous (ray a p) :=
  continuous_const.add (continuous_id.smul continuous_const)

variable {Ω : Set E} {a p y : E} {t : ℝ}

lemma ray_norm (a p : E) (ht : 0 ≤ t) : ‖ray a p t - a‖ = t * ‖p-a‖ := by
  rw [ray, add_sub_cancel_left,norm_smul,Real.norm_eq_abs,abs_of_nonneg ht]

lemma ray_outside (hr : 0 < ‖p-a‖) (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖)
    (ht : 1 < t) : ray a p t ∉ closure Ω := by
  intro he
  have h := hmax _ he
  rw [ray_norm a p (by linarith)] at h
  nlinarith

def rate (a p : E) (d : ℕ) (t : ℝ) (y : E) :=
  (-(↑(d-2) : ℝ) / t) * radial a (ray a p t) y d

lemma ray_newton_deriv (hd : 2 < d) (ht : 1 < t) (hy : ray a p t ≠ y) :
    HasDerivAt (fun u => newton (ray a p u) y d) (rate a p d t y) t := by
  have hn := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
  have h : HasDerivAt (fun u => ray a p u - y) (p-a) t := by
    simpa [ray] using (((hasDerivAt_id' t).smul_const (p-a)).const_add a).sub_const y
  have h' := (inv_root_power hn (by omega : 0 < d-2)).comp t h.norm_sq
  rw [show d-2+2 = d by omega] at h'
  simp only [Function.comp_def, Real.sqrt_sq (norm_nonneg _)] at h'
  simp only [newton,one_div]
  convert h' using 1
  unfold rate radial
  rw [show ray a p t - a = t • (p-a) by simp [ray], real_inner_smul_left,real_inner_comm]
  have ht' : 0 < t := by linarith
  field_simp

variable [MeasurableSpace E] [OpensMeasurableSpace E]
    {μ : Measure E} [IsFiniteMeasure μ]

omit [InnerProductSpace ℝ E] in
lemma compact_deriv {f g : ℝ → E → ℝ} (hk : IsCompact (closure Ω))
    (supp : WallSupport Ω μ) (ht : 1 < t)
    (hf : ∀ u > 1, ContinuousOn (f u) (closure Ω))
    (hg : ContinuousOn (fun z : ℝ × E => g z.1 z.2) (Set.Ioi 1 ×ˢ closure Ω))
    (hd : ∀ u > 1, ∀ y ∈ closure Ω, HasDerivAt (fun v => f v y) (g u y) u) :
    HasDerivAt (fun u => ∫ y, f u y ∂μ) (∫ y, g t y ∂μ) t := by
  let I := Set.Icc ((1+t)/2) (t+1)
  have hi : I ∈ 𝓝 t := Icc_mem_nhds (by linarith) (by linarith)
  have hs (u) (hu : u ∈ I) : 1 < u := lt_of_lt_of_le (by linarith) hu.1
  have hc : IsCompact I := isCompact_Icc
  have hi' := hg.mono (Set.prod_mono (show I ⊆ Set.Ioi 1 from fun _ hu => hs _ hu)
    (Set.Subset.refl _))
  obtain ⟨C,hC⟩ := (hc.prod hk).exists_bound_of_continuousOn hi'
  have hg' : ContinuousOn (g t) (closure Ω) :=
    hg.comp (continuous_const.prodMk continuous_id).continuousOn
      (fun _ hy => ⟨ht,hy⟩)
  exact (hasDerivAt_integral_of_dominated_loc_of_deriv_le
    (F := f) (F' := g) hi
    (eventually_of_mem hi fun u hu => (on_wall hk supp (hf u (hs _ hu))).aestronglyMeasurable)
    (on_wall hk supp (hf t ht)) (on_wall hk supp hg').aestronglyMeasurable
    (supp.1.mono fun y hy u hu => hC (u,y) ⟨hu,frontier_subset_closure hy⟩)
    (integrable_const C)
    (supp.1.mono fun y hy u hu => hd u (hs u hu) y (frontier_subset_closure hy))).2

theorem derivative_outside (hd : 2 < d) (hr : 0 < ‖p-a‖)
    (hk : IsCompact (closure Ω)) (ha : a ∈ Ω) (supp : WallSupport Ω μ)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) (mean : ExteriorMean Ω μ a d)
    (ht : 1 < t) :
    HasDerivAt (fun u => (∫ y, newton (ray a p u) y d ∂μ) -
      μ.real Set.univ * newton (ray a p u) a d) 0 t := by
  have hne (u) (hu : 1 < u) (y) (hy : y ∈ closure Ω) : ray a p u ≠ y :=
    fun e => ray_outside hr hmax hu (e.symm ▸ hy)
  have h1 (u) (hu : 1 < u) : ContinuousOn (fun y => newton (ray a p u) y d) (closure Ω) :=
    continuousOn_const.div ((continuous_const.sub continuous_id).norm.pow _).continuousOn
      (fun y hy => pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr (hne u hu y hy))))
  have h2 : ContinuousOn (fun z : ℝ × E => rate a p d z.1 z.2) (Set.Ioi 1 ×ˢ closure Ω) := by
    have cont := (ray_cont a p).comp (continuous_fst (X := ℝ) (Y := E))
    have hq : ContinuousOn (fun z : ℝ × E => -(↑(d-2) : ℝ)/z.1) (Set.Ioi 1 ×ˢ closure Ω) :=
      continuousOn_const.div continuous_fst.continuousOn
        (fun z hz => ne_of_gt (lt_trans zero_lt_one hz.1))
    exact hq.mul
      (((cont.sub continuous_const).continuousOn.inner (cont.sub continuous_snd).continuousOn).div
        ((cont.sub continuous_snd).norm.pow _).continuousOn
        (fun z hz => pow_ne_zero _ (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr (hne z.1 hz.1 z.2 hz.2)))))
  have ha' := hne t ht a (subset_closure ha)
  have h := (compact_deriv (f := fun u y => newton (ray a p u) y d) (g := rate a p d)
    hk supp ht h1 h2 (fun u hu y hy => ray_newton_deriv hd hu (hne u hu y hy))).sub
    ((ray_newton_deriv hd ht ha').const_mul (μ.real Set.univ))
  convert h using 1
  unfold rate
  rw [integral_const_mul, mean _ (ray_outside hr hmax ht),radial,
    real_inner_self_eq_norm_sq]
  have he : ‖ray a p t-a‖^2 / ‖ray a p t-a‖^d = 1/‖ray a p t-a‖^(d-2) := by
    have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr ha')
    apply (div_eq_div_iff (pow_ne_zero _ hn) (pow_ne_zero _ hn)).mpr
    rw [one_mul, ← pow_add,Nat.add_sub_of_le hd.le]
  rw [he]
  ring


lemma potential_at_infinity (hd : 2 < d) (hr : 0 < ‖p-a‖)
    (hk : IsCompact (closure Ω)) (supp : WallSupport Ω μ)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) :
    Tendsto (fun t => ∫ y, newton (ray a p t) y d ∂μ) atTop (𝓝 0) := by
  let r := ‖p-a‖
  have ht : Tendsto (fun t : ℝ => t*r-r) atTop atTop :=
    tendsto_atTop_add_const_right _ (-r) (Tendsto.atTop_mul_const hr tendsto_id)
  have hlim : Tendsto (fun t : ℝ => μ.real Set.univ * (1 / (t*r-r)^(d-2))) atTop (𝓝 0) := by
    simpa [one_div] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by omega : d-2 ≠ 0)).comp ht)).const_mul (μ.real Set.univ)
  refine squeeze_zero' (Eventually.of_forall fun t =>
    integral_nonneg (fun y => by unfold newton; positivity)) ?_ hlim
  filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
  have hr' : 0 < u*r-r := sub_pos.mpr (lt_mul_of_one_lt_left hr hu)
  have hbound (y) (hy : y ∈ closure Ω) : u*r-r ≤ ‖ray a p u-y‖ := by
    have h := norm_sub_norm_le (ray a p u-a) (y-a)
    rw [sub_sub_sub_cancel_right, ray_norm _ _ (by linarith)] at h
    exact le_trans (sub_le_sub_left (hmax y hy) _) h
  have ht' : Integrable (fun y => newton (ray a p u) y d) μ :=
    on_wall hk supp (continuousOn_const.div
      ((continuous_const.sub continuous_id).norm.pow _).continuousOn
      (fun y hy => pow_ne_zero _ (ne_of_gt (hr'.trans_le (hbound y hy)))))
  have hc := integral_mono_ae ht' (integrable_const (1/(u*r-r)^(d-2)))
    (supp.1.mono fun y hy => one_div_le_one_div_of_le (pow_pos hr' _)
      (pow_le_pow_left₀ hr'.le (hbound y (frontier_subset_closure hy)) _))
  simpa only [integral_const,smul_eq_mul] using hc

theorem ray_mean (hd : 2 < d) (hr : 0 < ‖p-a‖)
    (hk : IsCompact (closure Ω)) (ha : a ∈ Ω) (supp : WallSupport Ω μ)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) (mean : ExteriorMean Ω μ a d)
    (ht : 1 < t) :
    (∫ y, newton (ray a p t) y d ∂μ) = μ.real Set.univ * newton (ray a p t) a d := by
  let f := fun u => (∫ y, newton (ray a p u) y d ∂μ) -
      μ.real Set.univ * newton (ray a p u) a d
  have he (u) (hu : 1 < u) : HasDerivAt f 0 u :=
    derivative_outside hd hr hk ha supp hmax mean hu
  have hl : Tendsto (fun u => ‖ray a p u-a‖) atTop atTop := by
    apply (Tendsto.atTop_mul_const hr (tendsto_id (α := ℝ))).congr'
    exact (eventually_ge_atTop (0 : ℝ)).mono fun u hu => (ray_norm _ _ hu).symm
  have h0 : Tendsto (fun u => μ.real Set.univ * newton (ray a p u) a d) atTop (𝓝 0) := by
    simpa [newton,one_div] using (tendsto_inv_atTop_zero.comp
      ((tendsto_pow_atTop (by omega : d-2 ≠ 0)).comp hl)).const_mul (μ.real Set.univ)
  have hz : Tendsto f atTop (𝓝 0) := by
    simpa [f] using (potential_at_infinity hd hr hk supp hmax).sub h0
  have hh : f =ᶠ[atTop] (fun _ => f t) := by
    filter_upwards [eventually_gt_atTop (1 : ℝ)] with u hu
    exact (show IsOpen (Set.Ioi (1 : ℝ)) from isOpen_Ioi).is_const_of_deriv_eq_zero isPreconnected_Ioi
      (fun x hx => (he x hx).differentiableAt.differentiableWithinAt)
      (fun x hx => (he x hx).deriv) hu ht
  exact sub_eq_zero.mp (tendsto_nhds_unique (hz.congr' hh) tendsto_const_nhds).symm

theorem newton_boundary (hd : 2 < d) (hr : 0 < ‖p-a‖)
    (hk : IsCompact (closure Ω)) (ha : a ∈ Ω) (supp : WallSupport Ω μ)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) (mean : ExteriorMean Ω μ a d)
    (hne : ∀ᵐ y ∂μ, p ≠ y) (hint : Integrable (fun y => newton p y d) μ) :
    (∫ y, newton p y d ∂μ) = μ.real Set.univ / ‖p-a‖^(d-2) := by
  have he : ∀ᶠ u in 𝓝[>] (1 : ℝ), 1 < u := self_mem_nhdsWithin
  have hl (y : E) (hy : p ≠ y) :
      Tendsto (fun t => newton (ray a p t) y d) (𝓝[>] 1) (𝓝 (newton p y d)) := by
    have hh : ContinuousAt (fun t => newton (ray a p t) y d) 1 :=
      continuousAt_const.div (((ray_cont a p).sub continuous_const).norm.pow _).continuousAt
        (by change ‖ray a p 1-y‖^(d-2) ≠ 0; rw [ray_one]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))
    simpa only [ray_one] using hh.tendsto.mono_left (nhdsWithin_le_nhds (s := Set.Ioi 1))
  have hs : Tendsto (fun t => ∫ y, newton (ray a p t) y d ∂μ)
      (𝓝[>] 1) (𝓝 (∫ y, newton p y d ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint (hne.mono hl)
    · filter_upwards [he] with t ht
      apply Integrable.aestronglyMeasurable
      exact on_wall hk supp (continuousOn_const.div
        ((continuous_const.sub continuous_id).norm.pow _).continuousOn
        (fun y hy => pow_ne_zero _ (norm_ne_zero_iff.mpr
          (sub_ne_zero.mpr fun eq => ray_outside hr hmax ht (eq.symm ▸ hy)))))
    · filter_upwards [he] with t ht
      filter_upwards [hne,supp.1] with y hy hw
      have hle : ‖p-y‖ ≤ ‖ray a p t-y‖ := by
        have hm := hmax y (frontier_subset_closure hw)
        have h := (abs_real_inner_le_norm (p-a) (y-a))
        have h' : ⟪p-a,y-a⟫ ≤ ‖p-a‖^2 :=
          (le_abs_self _).trans (h.trans (by nlinarith))
        have hs1 : ‖p-y‖^2 = ‖p-a‖^2 - 2*⟪p-a,y-a⟫ + ‖y-a‖^2 := by
          simpa using norm_sub_sq_real (p-a) (y-a)
        have hs2 := norm_sub_sq_real (ray a p t-a) (y-a)
        rw [sub_sub_sub_cancel_right, ray_norm _ _ (by linarith),
          show ray a p t - a = t • (p-a) by simp [ray], real_inner_smul_left] at hs2
        apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
        nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h'),
          sq_nonneg ((t-1)*‖p-a‖)]
      rw [Real.norm_eq_abs, abs_of_nonneg (show 0 ≤ newton (ray a p t) y d by
        unfold newton; positivity)]
      exact one_div_le_one_div_of_le (pow_pos (norm_pos_iff.mpr (sub_ne_zero.mpr hy)) _)
        (pow_le_pow_left₀ (norm_nonneg _) hle _)
  have hpa : p ≠ a := sub_ne_zero.mp (norm_pos_iff.mp hr)
  have ht := (hl a hpa).const_mul (μ.real Set.univ)
  have hg := tendsto_nhds_unique_of_eventuallyEq hs ht
    (he.mono fun _ hu => ray_mean hd hr hk ha supp hmax mean hu)
  simpa only [newton,mul_one_div] using hg

end Szego.Geometry
