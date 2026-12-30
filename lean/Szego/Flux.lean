import Szego.Newton

/-! The constant-density Cauchy flux and the area comparison at a farthest
point. Subtracting the normal kernel before taking the limit leaves only
a weak singularity. The sign of the flux below uses z - y. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable [MeasurableSpace E] {Ω : Set E} {a p : E}
  {μ : Measure E} {ν : E → E} {σ : ℝ}

def flux (ν : E → E) (z y : E) (d : ℕ) : ℝ :=
  ⟪ν y, z-y⟫ / ‖z-y‖ ^ d

/-- Geometric and constant-density Cauchy data. None of these assumptions
contains F, its pole, the area comparison or a condition on the inverse. -/
structure Surface (Ω : Set E) (μ : Measure E) (ν : E → E) (σ : ℝ) (d : ℕ) : Prop where
  support : WallSupport Ω μ
  sigma_pos : 0 < σ
  normal : ∀ p ∈ frontier Ω, ‖ν p‖ = 1
  lip : ∀ p ∈ frontier Ω, ∃ C : ℝ, 0 ≤ C ∧
    ∀ y ∈ frontier Ω, ‖ν p - ν y‖ ≤ C * ‖p-y‖
  outward : ∀ p ∈ frontier Ω, ∀ w : E, w ≠ 0 →
    (∀ y ∈ closure Ω, ⟪w,y-p⟫ ≤ 0) → w = ‖w‖ • ν p
  nonatomic : ∀ p ∈ frontier Ω, ∀ᵐ y ∂μ, p ≠ y
  weak_singular : ∀ p ∈ frontier Ω, Integrable (fun y => newton p y d) μ
  outside : ∀ z ∉ closure Ω, Integrable (fun y => flux ν z y d) μ ∧
    (∫ y, flux ν z y d ∂μ) = 0
  half : ∀ p ∈ frontier Ω, Integrable (fun y => flux ν p y d) μ ∧
    (∫ y, flux ν p y d ∂μ) = -σ/2

lemma far_normal (s : Surface Ω μ ν σ d) (hp : p ∈ frontier Ω)
    (hr : 0 < ‖p-a‖) (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) :
    p-a = ‖p-a‖ • ν p := by
  apply s.outward p hp _ (norm_pos_iff.mp hr)
  intro y hy
  rw [show y-p = (y-a)-(p-a) by abel, inner_sub_right, real_inner_self_eq_norm_sq]
  have he := (le_abs_self ⟪p-a,y-a⟫).trans (abs_real_inner_le_norm _ _)
  nlinarith [hmax y hy]

omit [MeasurableSpace E] in
lemma ray_distance {t : ℝ} {y : E} (ht : 1 < t) (hm : ‖y-a‖ ≤ ‖p-a‖) :
    ‖p-y‖ ≤ ‖ray a p t-y‖ := by
  have h' : ⟪p-a,y-a⟫ ≤ ‖p-a‖^2 :=
    (le_abs_self _).trans ((abs_real_inner_le_norm _ _).trans (by nlinarith [norm_nonneg (p-a)]))
  have hs1 : ‖p-y‖^2 = ‖p-a‖^2 - 2*⟪p-a,y-a⟫ + ‖y-a‖^2 := by
    simpa using norm_sub_sq_real (p-a) (y-a)
  have hs2 := norm_sub_sq_real (ray a p t-a) (y-a)
  rw [sub_sub_sub_cancel_right, ray_norm _ _ (by linarith),
    show ray a p t - a = t • (p-a) by simp [ray], real_inner_smul_left] at hs2
  apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
  nlinarith [mul_nonneg (sub_nonneg.mpr ht.le) (sub_nonneg.mpr h'),
    sq_nonneg ((t-1)*‖p-a‖)]

def remainder (p : E) (ν : E → E) (d : ℕ) (z y : E) : ℝ :=
  ⟪ν p - ν y,z-y⟫ / ‖z-y‖^d

omit [MeasurableSpace E] in
lemma rem_bound {y z : E} {C : ℝ} (hd : 2 ≤ d) (hc : 0 ≤ C) (hne : p ≠ y)
    (h1 : ‖ν p - ν y‖ ≤ C * ‖p-y‖) (h2 : ‖p-y‖ ≤ ‖z-y‖) :
    ‖remainder p ν d z y‖ ≤ C * newton p y d := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hz := hp.trans_le h2
  rw [remainder, Real.norm_eq_abs, abs_div, abs_of_pos (pow_pos hz _)]
  calc
    _ ≤ (C * ‖z-y‖ * ‖z-y‖) / ‖z-y‖^d := by
      refine div_le_div_of_nonneg_right ((abs_real_inner_le_norm _ _).trans ?_) (by positivity)
      gcongr
      exact h1.trans (mul_le_mul_of_nonneg_left h2 hc)
    _ = C * (1/‖z-y‖^(d-2)) := by
      rw [mul_assoc, ← sq, mul_one_div]
      apply (div_eq_div_iff (pow_ne_zero _ hz.ne') (pow_ne_zero _ hz.ne')).mpr
      rw [mul_assoc, ← pow_add, Nat.add_sub_of_le hd]
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (one_div_le_one_div_of_le (pow_pos hp _) (pow_le_pow_left₀ hp.le h2 _)) hc

variable [OpensMeasurableSpace E] [IsFiniteMeasure μ]

lemma radial_integrable (hk : IsCompact (closure Ω)) (supp : WallSupport Ω μ)
    {z : E} (hz : z ∉ closure Ω) (a : E) (d : ℕ) :
    Integrable (fun y => radial a z y d) μ := by
  unfold radial
  exact on_wall hk supp ((continuousOn_const.inner (continuous_const.sub continuous_id).continuousOn).div
    ((continuous_const.sub continuous_id).norm.pow _).continuousOn
    (fun y hy => pow_ne_zero _ (norm_ne_zero_iff.mpr
      (sub_ne_zero.mpr fun e => hz (e.symm ▸ hy)))))

omit [MeasurableSpace E] [OpensMeasurableSpace E] [IsFiniteMeasure μ] in
lemma rem_formula (hn : p-a = ‖p-a‖ • ν p) (t : ℝ) (y : E) :
    radial a (ray a p t) y d = (t * ‖p-a‖) *
      (remainder p ν d (ray a p t) y + flux ν (ray a p t) y d) := by
  rw [radial, remainder, flux, ← add_div, ← inner_add_left, sub_add_cancel,
      show ray a p t - a = (t * ‖p-a‖) • ν p by
        rw [ray,add_sub_cancel_left, mul_smul, ← hn], real_inner_smul_left, mul_div_assoc]


theorem farthest_flux_ge_two (hd : 2 ≤ d) (hk : IsCompact (closure Ω))
    (s : Surface Ω μ ν σ d) (hp : p ∈ frontier Ω) (hr : 0 < ‖p-a‖)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) (mean : ExteriorMean Ω μ a d) :
    Integrable (fun y => radial a p y d) μ ∧
      (∫ y, radial a p y d ∂μ) = μ.real Set.univ / ‖p-a‖^(d-2) - σ * ‖p-a‖ / 2 := by
  let R := ‖p-a‖
  let f := fun t y => remainder p ν d (ray a p t) y
  have hn := far_normal s hp hr hmax
  have H (t : ℝ) (ht : 1 < t) :
      Integrable (f t) μ ∧
      (t * R) * (∫ y, f t y ∂μ) = μ.real Set.univ / (t * R)^(d-2) := by
    have hout := ray_outside hr hmax ht
    have hi := radial_integrable hk s.support hout a d
    obtain ⟨hj,hj0⟩ := s.outside _ hout
    have htr : t * R ≠ 0 := (mul_pos (by linarith : 0 < t) hr).ne'
    have hrep : f t = fun y => (t*R)⁻¹ * radial a (ray a p t) y d -
        flux ν (ray a p t) y d := by
      funext y
      rw [rem_formula hn t y, inv_mul_cancel_left₀ htr, add_sub_cancel_right]
    have hfi : Integrable (f t) μ := hrep.symm ▸ (hi.const_mul (t*R)⁻¹).sub hj
    refine ⟨hfi, ?_⟩
    have e := mean _ hout
    simp_rw [rem_formula hn t] at e
    rw [integral_const_mul,integral_add hfi hj, hj0,add_zero,ray_norm a p (by linarith)] at e
    exact e
  obtain ⟨C,hC,hlip⟩ := s.lip p hp
  have hdom := (s.weak_singular p hp).const_mul C
  have he : ∀ᶠ u in 𝓝[>] (1 : ℝ), 1 < u := self_mem_nhdsWithin
  have pt : ∀ᵐ y ∂μ, Tendsto (fun t => f t y) (𝓝[>] 1) (𝓝 (f 1 y)) := by
    filter_upwards [s.nonatomic p hp] with y hne
    have hc : ContinuousAt (fun t => f t y) 1 :=
      (continuousAt_const.inner ((ray_cont a p).sub continuous_const).continuousAt).div
        (((ray_cont a p).sub continuous_const).norm.pow _).continuousAt
        (by change ‖ray a p 1-y‖^d ≠ 0; rw [ray_one]; exact pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne)))
    exact hc.continuousWithinAt
  have lim : Tendsto (fun t => ∫ y, f t y ∂μ) (𝓝[>] 1) (𝓝 (∫ y, f 1 y ∂μ)) := by
    refine tendsto_integral_filter_of_dominated_convergence _
      (he.mono fun t ht => (H t ht).1.aestronglyMeasurable) ?_ hdom pt
    · filter_upwards [he] with t ht
      filter_upwards [s.nonatomic p hp,s.support.1] with y hne hy
      exact rem_bound hd hC hne (hlip y hy)
        (ray_distance ht (hmax y (frontier_subset_closure hy)))
  have hL : Tendsto (fun t : ℝ => t * R) (𝓝[>] 1) (𝓝 (1 * R)) :=
    (continuous_id.mul (continuous_const (y := R))).continuousWithinAt
  have hv := tendsto_nhds_unique_of_eventuallyEq (hL.mul lim)
    (tendsto_const_nhds.div (hL.pow (d-2)) (pow_ne_zero _ (by rw [one_mul]; exact hr.ne' : 1*R ≠ 0)))
    (he.mono fun t ht => (H t ht).2)
  rw [one_mul] at hv
  have hcont : Integrable (f 1) μ := by
    have hb : AEStronglyMeasurable (f 1) μ := by
      let g := fun t => if 1 < t then f t else (0 : E → ℝ)
      apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (1 : ℝ)) (f := g)
      · intro t
        by_cases ht : 1 < t
        · simpa only [g, if_pos ht] using (H t ht).1.aestronglyMeasurable
        · simp only [g, if_neg ht]
          exact aestronglyMeasurable_const
      · filter_upwards [pt] with y hy
        apply hy.congr'
        filter_upwards [he] with t ht
        simp [g,ht]
    apply hdom.mono' hb
    filter_upwards [s.nonatomic p hp,s.support.1] with y hne hy
    simp only [f,ray_one]
    exact rem_bound hd hC hne (hlip y hy) le_rfl
  have hp' : (fun y => radial a p y d) =
      fun y => R * (f 1 y + flux ν p y d) := by
    funext y
    simpa only [one_mul, ray_one, f, R] using rem_formula (d := d) hn 1 y
  change Integrable (fun y => radial a p y d) μ ∧
      (∫ y, (fun y => radial a p y d) y ∂μ) = _
  rw [hp']
  obtain ⟨hw,hw'⟩ := s.half p hp
  refine ⟨(hcont.add hw).const_mul R,?_⟩
  rw [integral_const_mul, integral_add hcont hw, hw', mul_add,hv]
  unfold R
  ring

theorem farthest_flux (hd : 2 < d) (hk : IsCompact (closure Ω))
    (s : Surface Ω μ ν σ d) (hp : p ∈ frontier Ω) (hr : 0 < ‖p-a‖)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) (mean : ExteriorMean Ω μ a d) :
    Integrable (fun y => radial a p y d) μ ∧
      (∫ y, radial a p y d ∂μ) = μ.real Set.univ / ‖p-a‖^(d-2) - σ * ‖p-a‖ / 2 :=
  farthest_flux_ge_two hd.le hk s hp hr hmax mean

end Szego.Geometry
