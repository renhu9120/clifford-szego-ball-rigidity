import SzegoDomain.CollarHessianEvaluation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def HessianError (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) (p : V) :=
  ‖a-p‖^(d+1) * ‖iteratedFDeriv ℝ 2
    (fun z => szegoKernel D ha z - mirror D p ‖a-p‖ z) a‖

/-- Uniform second order estimate at the moving pole, in the full
operator norm of the Fréchet Hessian. -/
theorem hessian_rate (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ (a : V) (ha : a ∈ D.inner) (p : V),
      Near D a p → ‖a-p‖ < r → HessianError D ha p ≤ C * Real.sqrt ‖a-p‖ := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hp : 0 < d := by omega
  obtain ⟨B,hB,hb⟩ := mirror_energy D hd s
  obtain ⟨M,hM,hm⟩ := mass_upper D hp
  obtain ⟨A,hA,hk⟩ := second_size hp
  let K := M + evalConstant d (d+1) A * B
  have hK : 0 < K := by unfold K evalConstant;positivity
  have hσ := sphereArea_pos hp
  refine ⟨r,K/sphereArea d,s.pos,by positivity,fun a ha p h hr => ?_⟩
  obtain ⟨u,hu,he⟩ := hb a ha p h hr
  let G := hardyField D (coords d) u
  have hs := h.pos
  have hf : ContDiffAt ℝ 2 G a :=
    (extension_regular D hp (axes_frame d) u.val ha).1.of_le (by simp)
  have hG : G =ᶠ[𝓝 a] fun z => szegoKernel D ha z - mirror D p ‖a-p‖ z :=
    eventually_of_mem (D.isOpen_inner.mem_nhds ha) fun _ hz => he hz
  have ht : ‖iteratedFDeriv ℝ 2 G a‖ ≤
      (K / sphereArea d * Real.sqrt ‖a-p‖) / ‖a-p‖^(d+1) := by
    apply hessian_bound hf (by positivity)
    intro v w hv hw
    have h₁ := scaled_estimate hd (j := d+1) (by omega) h hA (hm _ hs p) u hu
      (fun y => secondKernel v w (a,y)) (fun y hy => hk a y (fun e =>
        (show D.ρ a < 0 from ha).ne (e.symm ▸ (show D.ρ y = 0 from hy))) v w hv hw)
    rw [← second_eval D hp u ha v w,norm_smul,norm_smul,
      Real.norm_of_nonneg (by positivity : 0 ≤ (2*‖a-p‖)^(d+1)),
      Real.norm_of_nonneg hσ.le] at h₁
    rw [le_div_iff₀ (by positivity),div_mul_eq_mul_div,le_div_iff₀ hσ,mul_comm,← mul_assoc]
    refine le_trans ?_ h₁
    have hpw := pow_le_pow_left₀ hs.le (show ‖a-p‖ ≤ 2*‖a-p‖ by linarith) (d+1)
    refine Eq.trans_le ?_ (mul_le_mul_of_nonneg_right hpw
      (mul_nonneg hσ.le (norm_nonneg (pd w (pd v G) a))))
    ring
  rw [HessianError,← (hG.iteratedFDeriv ℝ 2).eq_of_nhds,mul_comm]
  exact (le_div_iff₀ (by positivity)).mp ht

theorem hessian_small (D : SmoothDomain d) (hd : 2 ≤ d) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ (a : V) (ha : a ∈ D.inner) (p : V), Near D a p → ‖a-p‖ < δ →
      HessianError D ha p < ε := by
  obtain ⟨r,C,hr,_,hc⟩ := hessian_rate D hd
  have ht : Continuous (fun x : ℝ => C * Real.sqrt x) := by fun_prop
  obtain ⟨b,hb,he⟩ := Metric.mem_nhds_iff.mp
    ((ht.tendsto 0).eventually (gt_mem_nhds (by simp [hε] : C * Real.sqrt 0 < ε)))
  refine ⟨min r b,lt_min hr hb,fun a ha p h hu => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp hu
  exact (hc a ha p h h₁).trans_lt (he (by rw [mem_ball_zero_iff,Real.norm_of_nonneg (norm_nonneg _)];exact h₂))


end Szego.Geometry.Pole
