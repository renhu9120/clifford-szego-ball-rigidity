import Szego.TangentBalls

/-! Newton integrability and absence of atoms from the dimension of the surface
measure. This proof uses only a finite measure and upper growth on balls. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry

variable {E : Type*} [NormedAddCommGroup E] [MeasurableSpace E] [OpensMeasurableSpace E]
  {μ : Measure E} [IsFiniteMeasure μ] {p : E} {k : ℕ} {C : ℝ}

omit [OpensMeasurableSpace E] in
theorem no_point_mass (h : ∀ t : ℝ, 0 < t →
    μ.real (Metric.ball p t) ≤ C * t^(k+1)) : ∀ᵐ y ∂μ, p ≠ y := by
  have hh : μ.real {p} = 0 := by
    apply le_antisymm _ measureReal_nonneg
    have ht : Tendsto (fun t : ℝ => C * t^(k+1)) (𝓝[>] 0) (𝓝 0) := by
      have e : Continuous (fun t : ℝ => C * t^(k+1)) :=
        by fun_prop
      simpa using (e.tendsto 0).mono_left (nhdsWithin_le_nhds (s := Set.Ioi 0))
    apply ge_of_tendsto ht
    filter_upwards [self_mem_nhdsWithin] with t ht'
    exact (measureReal_mono (Set.singleton_subset_iff.mpr (Metric.mem_ball_self ht'))).trans
      (h t ht')
  have h0 : μ {p} = 0 := (measureReal_eq_zero_iff (measure_ne_top μ _)).mp hh
  rw [ae_iff]
  simpa [eq_comm] using h0

theorem weak_kernel
    (h : ∀ t : ℝ, 0 < t → μ.real (Metric.ball p t) ≤ C * t^(k+1)) :
    Integrable (fun y => 1 / ‖p-y‖^k) μ := by
  let f := fun y : E => 1 / ‖p-y‖^k
  let S := fun i : ℕ => {y : E | 1 / 2^(i+1) ≤ ‖p-y‖ ∧ ‖p-y‖ ≤ 1/2^i}
  have hc : Continuous (fun y : E => ‖p-y‖) := (continuous_const.sub continuous_id).norm
  have hm : Measurable f := measurable_const.div (hc.measurable.pow_const _)
  have hs (i) : MeasurableSet (S i) :=
    (measurableSet_le measurable_const hc.measurable).inter
      (measurableSet_le hc.measurable measurable_const)
  have bound (i) : ∀ᵐ y ∂μ.restrict (S i), ‖f y‖ ≤ (2^(i+1) : ℝ)^k := by
    filter_upwards [ae_restrict_mem (hs i)] with y hy
    have h₁ : 1 / 2^(i+1) ≤ ‖p-y‖ := hy.1
    have e := one_div_le_one_div_of_le (pow_pos (by positivity : (0:ℝ) < 1 / 2^(i+1)) k)
      (pow_le_pow_left₀ (by positivity) h₁ k)
    rw [div_pow, one_pow, one_div_one_div] at e
    rw [Real.norm_eq_abs, abs_of_nonneg (by unfold f; positivity : 0 ≤ f y)]
    exact e
  have hi (i) : IntegrableOn f (S i) μ :=
    (integrable_const _).mono' hm.aestronglyMeasurable (bound i)
  have est (i) : (∫ y in S i, ‖f y‖ ∂μ) ≤
      C * (2:ℝ)^(k+1) * 2^k * (1/2)^i := by
    have sub : S i ⊆ Metric.ball p (2/2^i) := by
      intro y hy
      rw [Metric.mem_ball,dist_eq_norm,norm_sub_rev]
      exact lt_of_le_of_lt hy.2 (by gcongr; norm_num)
    calc
      _ ≤ ∫ _ in S i, (2^(i+1) : ℝ)^k ∂μ :=
        integral_mono_ae (hi i).norm (integrable_const _) (bound i)
      _ = μ.real (S i) * (2^(i+1) : ℝ)^k := by rw [setIntegral_const,smul_eq_mul]
      _ ≤ (C * (2/2^i : ℝ)^(k+1)) * (2^(i+1) : ℝ)^k :=
        mul_le_mul_of_nonneg_right ((measureReal_mono sub).trans (h _ (by positivity)))
          (by positivity)
      _ = _ := by
        rw [div_pow, pow_succ (2:ℝ) i, mul_pow, pow_succ ((2:ℝ)^i), div_pow]
        field_simp
        rw [one_pow,mul_one]
  have hsmall := integrableOn_iUnion_of_summable_integral_norm hi
    (Summable.of_nonneg_of_le (fun i => integral_nonneg fun _ => norm_nonneg _) est
      ((summable_geometric_of_lt_one (by norm_num : (0:ℝ) ≤ 1/2) (by norm_num)).mul_left _))
  let B := {y : E | 1 ≤ ‖p-y‖}
  have hbig : IntegrableOn f B μ := by
    apply (integrable_const (1:ℝ)).mono' hm.aestronglyMeasurable
    filter_upwards [ae_restrict_mem (show MeasurableSet B from
      measurableSet_le measurable_const hc.measurable)] with y hy
    rw [Real.norm_eq_abs,abs_of_nonneg (by unfold f; positivity : 0 ≤ f y)]
    simpa only [one_div_one] using one_div_le_one_div_of_le (by norm_num : (0:ℝ) < 1)
      (one_le_pow₀ (n := k) (show 1 ≤ ‖p-y‖ from hy))
  have ht := hsmall.union hbig
  have full : ∀ᵐ y ∂μ, y ∈ (⋃ i, S i) ∪ B := by
    filter_upwards [no_point_mass h] with y hy
    by_cases hb : 1 ≤ ‖p-y‖
    · exact Or.inr hb
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hy)
    obtain ⟨i,hl,hu⟩ := exists_nat_pow_near (show (1:ℝ) ≤ 1/‖p-y‖ from
      (le_div_iff₀ hp).mpr (by linarith)) (by norm_num : (1:ℝ)<2)
    apply Or.inl
    refine Set.mem_iUnion.mpr ⟨i,?_,?_⟩
    · rw [div_le_iff₀ (by positivity)]
      exact le_of_lt ((div_lt_iff₀ hp).mp hu |>.trans_eq (mul_comm _ _))
    · rw [le_div_iff₀ (by positivity),mul_comm]
      exact (le_div_iff₀ hp).mp hl
  rwa [IntegrableOn,Measure.restrict_eq_self_of_ae_mem full] at ht


variable [InnerProductSpace ℝ E] {Ω : Set E} {ν : E → E} {σ : ℝ} {d : ℕ}

/-- The surface interface follows from a defining function, elementary
area bounds and the Gauss formula away from the surface. -/
theorem surface_of_estimates (hd : 2 ≤ d) (ho : IsOpen Ω)
    (ρ m : E → ℝ)
    (hneg : ∀ y, ρ y < 0 → y ∈ Ω) (hpos : ∀ y, 0 < ρ y → y ∉ closure Ω)
    (hunit : ∀ p ∈ frontier Ω, ‖ν p‖ = 1)
    {c L : ℝ} (hc : 0 < c) (hm : ∀ p ∈ frontier Ω, c ≤ m p)
    (hL : 0 < L) (ht : ∀ p ∈ frontier Ω, ∀ y, ‖y-p‖ ≤ 1 →
       |ρ y - m p * ⟪ν p,y-p⟫| ≤ L*‖y-p‖^2)
    (hs : ∀ᵐ y ∂μ, y ∈ frontier Ω)
    (hlo : ∀ p ∈ frontier Ω, ∀ t : ℝ, 0 < t → 0 < μ (Metric.ball p t))
    (hup : ∀ p ∈ frontier Ω, ∀ t : ℝ, 0 < t →
        μ.real (Metric.ball p t) ≤ C * t^(d-1))
    (hσ : 0 < σ) (gauss : GaussOff Ω μ ν σ d) :
    Surface Ω μ ν σ d := by
  obtain ⟨r,s⟩ := rolling_of_taylor ρ m hneg hpos hunit hc hm hL ht
  have hg (p) (hp : p ∈ frontier Ω) (t : ℝ) (ht : 0 < t) :
      μ.real (Metric.ball p t) ≤ C*t^(d-2+1) := by
    rw [show d-2+1 = d-1 by omega]
    exact hup p hp t ht
  exact surface_of_gauss hd ho s (support_of_ball_mass hs hlo) hσ gauss
    (fun p hp => no_point_mass (hg p hp)) (fun p hp => weak_kernel (hg p hp))

end Szego.Geometry
