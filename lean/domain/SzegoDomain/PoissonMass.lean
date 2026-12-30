import SzegoDomain.ParaRepresentation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def approxKernel (t : ℝ) (x y : V) := t / (t + ‖x-y‖)^d

lemma approx_symm (t : ℝ) (x y : V) : approxKernel t x y = approxKernel t y x := by
  rw [approxKernel,approxKernel,norm_sub_rev]

lemma approx_nn {t : ℝ} (ht : 0 < t) (x y : V) : 0 ≤ approxKernel t x y := by
  unfold approxKernel;positivity

lemma approx_bound {t : ℝ} (ht : 0 < t) (x y : V) : approxKernel t x y ≤ t / t^d := by
  unfold approxKernel
  exact div_le_div_of_nonneg_left ht.le (by positivity)
    (pow_le_pow_left₀ ht.le (le_add_of_nonneg_right (norm_nonneg _)) _)

lemma approx_cont {t : ℝ} (ht : 0 < t) :
    Continuous (Function.uncurry (approxKernel (d := d) t)) := by
  unfold Function.uncurry approxKernel
  exact continuous_const.div₀ (by fun_prop) (fun p => by positivity)

lemma mass_integrable (D : SmoothDomain d) {t : ℝ} (ht : 0 < t) (x : V) :
    Integrable (approxKernel t x) D.surfaceMeasure :=
  D.integrable_of_continuousOn ((approx_cont ht).comp
    (continuous_const.prodMk continuous_id)).continuousOn

lemma mass_upper (D : SmoothDomain d) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ t : ℝ, 0 < t → ∀ x : V,
      (∫ y, approxKernel t x y ∂D.surfaceMeasure) ≤ C := by
  obtain ⟨A,hA,hu⟩ := D.exists_surfaceMeasure_ball_le_ofReal hd
  let C := A*2^(d-1)
  have hC : 0 < C := by unfold C;positivity
  refine ⟨A+2*C,by positivity,?_⟩
  intro t ht x
  let μ := D.surfaceMeasure
  let r := fun i : ℕ => (2:ℝ)^i*t
  let S := fun i => ball x (r i)
  have hr (i) : 0 < r i := by unfold r;positivity
  have hS : Monotone S := by
    intro i j hij
    apply ball_subset_ball
    unfold r
    gcongr
    norm_num
  have full : (⋃ i, S i) = univ := by
    apply eq_univ_of_forall
    intro y
    obtain ⟨i,hi⟩ := ((tendsto_pow_atTop_atTop_of_one_lt (by norm_num : (1:ℝ)<2)).eventually
      (eventually_gt_atTop (dist y x / t))).exists
    exact mem_iUnion.mpr ⟨i,(div_lt_iff₀ ht).mp hi⟩
  have hm (s) (hs : 0 < s) : μ.real (ball x s) ≤ A*s^(d-1) := by
    exact (ENNReal.toReal_mono (by finiteness) (hu x s hs)).trans
      (le_of_eq (ENNReal.toReal_ofReal (by positivity)))
  have hi := mass_integrable D ht x
  have bound (i) : (∫ y in S i, approxKernel t x y ∂μ) ≤ A + 2*C*(1-1/2^i) := by
    induction i with
    | zero =>
      simp only [S,r,pow_zero,one_mul,div_one,sub_self,mul_zero,add_zero]
      calc
        _ ≤ ∫ _ in ball x t, t/t^d ∂μ :=
          integral_mono hi.integrableOn (integrable_const _) (fun y => approx_bound ht x y)
        _ = μ.real (ball x t) * (t/t^d) := by rw [setIntegral_const,smul_eq_mul]
        _ ≤ A*t^(d-1)*(t/t^d) := by gcongr;exact hm _ ht
        _ = A := by
          rw [← mul_div_assoc, mul_assoc,← pow_succ,Nat.sub_add_cancel hd]
          field_simp
    | succ i ih =>
      have hi' := hr i
      have est : (∫ y in S (i+1) \ S i, approxKernel t x y ∂μ) ≤ C / 2^i := by
        calc
          _ ≤ ∫ _ in S (i+1) \ S i, t/(r i)^d ∂μ := by
            apply setIntegral_mono_on hi.integrableOn (integrable_const _)
              (measurableSet_ball.diff measurableSet_ball)
            intro y hy
            have h : r i ≤ ‖x-y‖ := by
              rw [norm_sub_rev,← dist_eq_norm]
              exact le_of_not_gt (fun h => hy.2 h)
            exact div_le_div_of_nonneg_left ht.le (by positivity)
              (pow_le_pow_left₀ hi'.le (h.trans (le_add_of_nonneg_left ht.le)) _)
          _ = μ.real (S (i+1) \ S i) * (t/(r i)^d) := by rw [setIntegral_const,smul_eq_mul]
          _ ≤ A*(r (i+1))^(d-1)*(t/(r i)^d) :=
            mul_le_mul_of_nonneg_right ((measureReal_mono sdiff_subset).trans (hm _ (hr _)))
              (by positivity)
          _ = C / 2^i := by
            rw [show r (i+1) = 2*r i by unfold r;rw [pow_succ];ring,mul_pow]
            have e : r i ^ d = r i ^ (d-1) * r i := by rw [← pow_succ,Nat.sub_add_cancel hd]
            rw [e]
            unfold C r
            field_simp
      rw [setIntegral_sdiff measurableSet_ball hi.integrableOn (hS (Nat.le_succ i))] at est
      have eq : A + 2*C*(1-1/2^i) + C/2^i = A+2*C*(1-1/2^(i+1)) := by
        rw [pow_succ];ring
      rw [← eq]
      linarith
  have lim := tendsto_setIntegral_of_monotone (s := S) (fun _ => measurableSet_ball)
    hS hi.integrableOn
  rw [full,setIntegral_univ] at lim
  refine le_of_tendsto lim (Eventually.of_forall fun i => (bound i).trans ?_)
  exact add_le_add_right (mul_le_of_le_one_right (by positivity)
    (sub_le_self _ (by positivity))) _


lemma mass_lower (D : SmoothDomain d) (hd : 0 < d) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ x ∈ D.boundary,
      c ≤ ∫ y, approxKernel t x y ∂D.surfaceMeasure := by
  obtain ⟨r,b,hr,hb,hlo⟩ := D.exists_le_surfaceMeasure_ball hd
  refine ⟨b/2^d,by positivity,?_⟩
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t ht ht'
  intro x hx
  have hp : 0 < t := ht
  have hi := mass_integrable D hp x
  calc
    _ = b * t^(d-1) * (t/(2*t)^d) := by
      rw [mul_pow,← mul_div_assoc,mul_assoc b,← pow_succ,Nat.sub_add_cancel hd]
      field_simp
    _ ≤ D.surfaceMeasure.real (ball x t) * (t/(2*t)^d) :=
      mul_le_mul_of_nonneg_right (hlo x hx t hp (show t < r from ht').le) (by positivity)
    _ = ∫ _ in ball x t, t/(2*t)^d ∂D.surfaceMeasure := by rw [setIntegral_const,smul_eq_mul]
    _ ≤ ∫ y in ball x t, approxKernel t x y ∂D.surfaceMeasure := by
      apply setIntegral_mono_on (integrable_const _) hi.integrableOn measurableSet_ball
      intro y hy
      rw [mem_ball,dist_eq_norm,norm_sub_rev] at hy
      exact div_le_div_of_nonneg_left hp.le (by positivity)
        (pow_le_pow_left₀ (by positivity) (by linarith) d)
    _ ≤ _ := setIntegral_le_integral hi (Eventually.of_forall (approx_nn hp x))

lemma smooth_rolling (D : SmoothDomain d) :
    ∃ r : ℝ, Rolling D.inner D.normal r := by
  obtain ⟨δ,hδ,_,c,hc,hgrad⟩ := D.exists_collar
  obtain ⟨L,hL,hT⟩ := D.exists_taylor_at_boundary
  have pos (y : V) (hy : 0 < D.ρ y) : y ∉ closure D.inner := by
    rw [D.closure_inner]
    exact not_le.mpr hy
  refine rolling_of_taylor D.ρ (fun y => ‖gradient D.ρ y‖) (fun _ hy => hy) pos ?_ hc ?_ hL ?_
  · rw [D.frontier_inner]
    exact fun _ hy => D.norm_normal_of_mem_boundary hy
  · rw [D.frontier_inner]
    intro p hp
    exact hgrad p (by rw [show D.ρ p = 0 from hp,abs_zero];exact hδ.le)
  · rw [D.frontier_inner]
    intro p hp y hy
    have h := hT p hp y hy
    rw [real_inner_comm,D.inner_gradient_eq,real_inner_comm] at h
    exact h

end Szego.Geometry
