import Szego.SymmetricBound

/-! Boundary flux at a point as the symmetric limit from its two normal rays. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {Ω : Set E} {ν : E → E} {r t : ℝ} {p y : E}

namespace Rolling

lemma sides (s : Rolling Ω ν r) (hp : p ∈ frontier Ω) (ht : 0 < t) (ht' : t < r) :
    p - t • ν p ∈ Ω ∧ p + t • ν p ∉ closure Ω := by
  constructor
  · apply s.inner_ball p hp
    rw [Metric.mem_ball,dist_eq_norm,show p-t • ν p-(p-r • ν p) =
      (r-t) • ν p by rw [sub_smul]; abel, norm_smul,Real.norm_eq_abs,
      abs_of_pos (by linarith),s.unit _ hp,mul_one]
    linarith
  · apply s.outer_ball p hp
    rw [Metric.mem_ball,dist_eq_norm,show p+t • ν p-(p+r • ν p) =
      (t-r) • ν p by rw [sub_smul]; abel,norm_smul,Real.norm_eq_abs,
      abs_of_neg (by linarith),s.unit _ hp,mul_one]
    linarith

lemma ray_comparison (s : Rolling Ω ν r) (ho : IsOpen Ω) (hp : p ∈ frontier Ω)
    (hy : y ∈ frontier Ω) (ht : 0 < t) (ht' : t < r) :
    t ≤ ‖p+t • ν p-y‖ ∧ t ≤ ‖p-t • ν p-y‖ ∧
    ‖p-y‖ ≤ 2*‖p+t • ν p-y‖ ∧ ‖p-y‖ ≤ 2*‖p-t • ν p-y‖ ∧
    |‖p+t • ν p-y‖^2 - ‖p-t • ν p-y‖^2| ≤ 4*t*(2*r)⁻¹*‖p-y‖^2 := by
  have hr := s.pos
  have h := s.chord ho hp hy
  rw [← neg_sub p y,inner_neg_right,abs_neg,norm_neg] at h
  have hg : ‖t • ν p‖ = t := by rw [norm_smul,Real.norm_eq_abs,abs_of_pos ht,s.unit _ hp,mul_one]
  have hu : ‖p+t • ν p-y‖^2 = ‖p-y‖^2 + 2*t*⟪ν p,p-y⟫ + t^2 := by
    rw [add_sub_right_comm, norm_add_sq_real,real_inner_smul_right,hg,real_inner_comm]
    ring
  have hv : ‖p-t • ν p-y‖^2 = ‖p-y‖^2 - 2*t*⟪ν p,p-y⟫ + t^2 := by
    rw [sub_right_comm,norm_sub_sq_real,real_inner_smul_right,hg,real_inner_comm]
    ring
  have hk : 2*t*|⟪ν p,p-y⟫| ≤ ‖p-y‖^2 := by
    calc
      _ ≤ 2*r * ((2*r)⁻¹*‖p-y‖^2) := by gcongr
      _ = _ := mul_inv_cancel_left₀ (by linarith) _
  rw [← abs_of_pos (show 0 < 2*t by positivity), ← abs_mul, abs_le] at hk
  have hx : t ≤ ‖p+t • ν p-y‖ := (sq_le_sq₀ ht.le (norm_nonneg _)).mp (by linarith)
  have hz : t ≤ ‖p-t • ν p-y‖ := (sq_le_sq₀ ht.le (norm_nonneg _)).mp (by linarith)
  refine ⟨hx,hz,?_,?_,?_⟩
  · have hh := norm_sub_le (p+t • ν p-y) (t • ν p)
    rw [show p+t • ν p-y-t • ν p = p-y by abel,hg] at hh
    linarith
  · have hh := norm_add_le (p-t • ν p-y) (t • ν p)
    rw [show p-t • ν p-y+t • ν p = p-y by abel,hg] at hh
    linarith
  · rw [hu,hv,show ‖p-y‖^2+2*t*⟪ν p,p-y⟫+t^2-(‖p-y‖^2-2*t*⟪ν p,p-y⟫+t^2)
        = 4*t*⟪ν p,p-y⟫ by ring, abs_mul,abs_of_pos (by positivity : 0 < 4*t),mul_assoc (4*t) ((2*r)⁻¹)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

lemma paired_estimate (s : Rolling Ω ν r) (ho : IsOpen Ω) (hd : 2 ≤ d)
    (hp : p ∈ frontier Ω) (hy : y ∈ frontier Ω) (hne : p ≠ y)
    (ht : 0 < t) (ht' : t < r) :
    ‖flux ν (p+t • ν p) y d + flux ν (p-t • ν p) y d‖ ≤
      ((2+4*d)*(2*r)⁻¹*2^d) * newton p y d := by
  obtain ⟨hx,hz,hsx,hsz,h⟩ := s.ray_comparison ho hp hy ht ht'
  have hv := abs_real_inner_le_norm (ν y) (ν p)
  rw [s.unit _ hp,s.unit _ hy,one_mul] at hv
  have hp' := s.pos
  unfold flux
  rw [Real.norm_eq_abs,show ⟪ν y,p+t • ν p-y⟫ = ⟪ν y,p-y⟫ + t * ⟪ν y,ν p⟫ by
    rw [add_sub_right_comm,inner_add_right,real_inner_smul_right],
    show ⟪ν y,p-t • ν p-y⟫ = ⟪ν y,p-y⟫ - t * ⟪ν y,ν p⟫ by
      rw [sub_right_comm,inner_sub_right,real_inner_smul_right]]
  exact even_bound (norm_pos_iff.mpr (sub_ne_zero.mpr hne)) ht (by positivity)
    hx hz hsx hsz h (s.chord ho hy hp) hv hd

end Rolling

variable [MeasurableSpace E] {μ : Measure E} {σ : ℝ}

open Classical in
/-- The scalar Gauss formula at points off the surface only. -/
def GaussOff (Ω : Set E) (μ : Measure E) (ν : E → E) (σ : ℝ) (d : ℕ) : Prop :=
  ∀ z ∉ frontier Ω, Integrable (fun y => flux ν z y d) μ ∧
    (∫ y, flux ν z y d ∂μ) = if z ∈ Ω then -σ else 0

omit [InnerProductSpace ℝ E] [NormedAddCommGroup E] in
lemma integral_at_zero {f : ℝ → E → ℝ} {g : E → ℝ} (hr : 0 < r)
    (hg : Integrable g μ)
    (hf : ∀ t ∈ Set.Ioo 0 r, Integrable (f t) μ)
    (hd : ∀ t ∈ Set.Ioo 0 r, ∀ᵐ y ∂μ, ‖f t y‖ ≤ g y)
    (hlim : ∀ᵐ y ∂μ, ContinuousAt (fun t => f t y) 0) :
    Integrable (f 0) μ ∧
      Tendsto (fun t => ∫ y, f t y ∂μ) (𝓝[>] 0) (𝓝 (∫ y, f 0 y ∂μ)) := by
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 r := Ioo_mem_nhdsGT hr
  have pt : ∀ᵐ y ∂μ, Tendsto (fun t => f t y) (𝓝[>] 0) (𝓝 (f 0 y)) :=
    hlim.mono fun _ h => h.continuousWithinAt
  have lim := tendsto_integral_filter_of_dominated_convergence _
    (he.mono fun t ht => (hf t ht).aestronglyMeasurable)
    (he.mono hd) hg pt
  have hm : AEStronglyMeasurable (f 0) μ := by
    let h := fun t => if t ∈ Set.Ioo 0 r then f t else (0 : E → ℝ)
    apply aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0 : ℝ)) (f := h)
    · intro t
      by_cases ht : t ∈ Set.Ioo 0 r
      · simpa only [h,if_pos ht] using (hf t ht).1
      · simp only [h,if_neg ht]
        exact aestronglyMeasurable_const
    · exact pt.mono fun y hy => hy.congr' (he.mono fun t ht => by simp only [h, if_pos ht])
  refine ⟨hg.mono' hm ?_,lim⟩
  let u := fun n : ℕ => r / (n+2 : ℝ)
  have hut : Tendsto u atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop (tendsto_atTop_add_const_right _ 2 tendsto_natCast_atTop_atTop)
  have hI (n) : u n ∈ Set.Ioo 0 r := by
    unfold u
    exact ⟨by positivity,div_lt_self hr (by linarith [(Nat.cast_nonneg n : (0:ℝ) ≤ n)])⟩
  filter_upwards [hlim, ae_all_iff.mpr fun n => hd (u n) (hI n)] with y hy h
  exact le_of_tendsto (hy.tendsto.comp hut).norm (Eventually.of_forall h)

theorem half_of_gauss (hd : 2 ≤ d) (ho : IsOpen Ω) (s : Rolling Ω ν r)
    (support : WallSupport Ω μ) (gauss : GaussOff Ω μ ν σ d)
    (hp : p ∈ frontier Ω) (hne : ∀ᵐ y ∂μ, p ≠ y)
    (weak : Integrable (fun y => newton p y d) μ) :
    Integrable (fun y => flux ν p y d) μ ∧
    (∫ y, flux ν p y d ∂μ) = -σ/2 := by
  let f := fun t : ℝ => fun y => flux ν (p+t • ν p) y d + flux ν (p-t • ν p) y d
  have h (t) (ht : t ∈ Set.Ioo 0 r) :
      Integrable (f t) μ ∧ (∫ y, f t y ∂μ) = -σ := by
    obtain ⟨hi,he⟩ := s.sides hp ht.1 ht.2
    obtain ⟨hoi,heo⟩ := gauss _ (show p+t • ν p ∉ frontier Ω from
      fun h => he (frontier_subset_closure h))
    obtain ⟨hii,hei⟩ := gauss _ (show p-t • ν p ∉ frontier Ω by
      rw [ho.frontier_eq]; exact fun h => h.2 hi)
    refine ⟨hoi.add hii,?_⟩
    unfold f
    rw [integral_add hoi hii,heo,hei,if_neg (show p+t • ν p ∉ Ω from fun h => he (subset_closure h)),if_pos hi,zero_add]
  have ht (y) (hy : p ≠ y) : ContinuousAt (fun t => f t y) 0 := by
    have hc : ContinuousAt (fun z => flux ν z y d) p :=
      (continuousAt_const.inner (continuous_id.sub continuous_const).continuousAt).div
      ((continuous_id.sub continuous_const).norm.pow _).continuousAt
      (pow_ne_zero _ (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hy)))
    have h1 : Tendsto (fun t : ℝ => p+t • ν p) (𝓝 0) (𝓝 p) := by
      simpa only [zero_smul,add_zero] using
        (show Continuous (fun t : ℝ => p+t • ν p) from
          continuous_const.add (continuous_id.smul continuous_const)).tendsto 0
    have h2 : Tendsto (fun t : ℝ => p-t • ν p) (𝓝 0) (𝓝 p) := by
      simpa only [zero_smul,sub_zero] using
        (show Continuous (fun t : ℝ => p-t • ν p) from
          continuous_const.sub (continuous_id.smul continuous_const)).tendsto 0
    have hh := (hc.tendsto.comp h1).add (hc.tendsto.comp h2)
    simpa only [ContinuousAt,f,zero_smul,add_zero,sub_zero,Function.comp_def] using hh
  obtain ⟨hi,hl⟩ := integral_at_zero (f := f) s.pos
    (weak.const_mul ((2+4*d)*(2*r)⁻¹*2^d)) (fun t h' => (h t h').1)
    (fun t h' => (hne.and support.1).mono fun y hy =>
      s.paired_estimate ho hd hp hy.2 hy.1 h'.1 h'.2) (hne.mono ht)
  have he : ∀ᶠ t in 𝓝[>] (0 : ℝ), t ∈ Set.Ioo 0 r := Ioo_mem_nhdsGT s.pos
  have hz := tendsto_nhds_unique_of_eventuallyEq hl (tendsto_const_nhds (x := -σ))
    (he.mono fun t h' => (h t h').2)
  have e : f 0 = fun y => 2 * flux ν p y d := by
    funext y
    simp [f,two_mul]
  rw [e] at hi hz
  have hf : Integrable (fun y => flux ν p y d) μ := by
    simpa [← mul_assoc] using hi.const_mul (1/2 : ℝ)
  rw [integral_const_mul] at hz
  exact ⟨hf,by linarith⟩



/-- Construction of Surface from off-wall flux and a rolling radius.
In particular the half jump is now a conclusion. -/
theorem surface_of_gauss (hd : 2 ≤ d) (ho : IsOpen Ω) (s : Rolling Ω ν r)
    (support : WallSupport Ω μ) (hσ : 0 < σ) (gauss : GaussOff Ω μ ν σ d)
    (hne : ∀ p ∈ frontier Ω, ∀ᵐ y ∂μ, p ≠ y)
    (weak : ∀ p ∈ frontier Ω, Integrable (fun y => newton p y d) μ) :
    Surface Ω μ ν σ d where
  support := support
  sigma_pos := hσ
  normal := s.unit
  lip p hp := ⟨r⁻¹, inv_nonneg.mpr s.pos.le, fun _ hy => s.normal_lip hp hy⟩
  outward _ hp := s.normal_direction hp
  nonatomic := hne
  weak_singular := weak
  outside z hz := by
    obtain ⟨h,e⟩ := gauss z (fun h => hz (frontier_subset_closure h))
    exact ⟨h,e.trans (if_neg (fun h => hz (subset_closure h)))⟩
  half p hp := half_of_gauss hd ho s support gauss hp (hne p hp) (weak p hp)

end Szego.Geometry
