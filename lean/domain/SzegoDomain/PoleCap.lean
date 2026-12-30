import SzegoDomain.CayleyCones

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

lemma cap_lower (n : ℕ) : ∃ c : ℝ, 0 < c ∧ ∀ a : ℝ, 0 < a → a ≤ 1 →
    c * a^n ≤ (target n).surfaceMeasure.real (ball 0 a) := by
  obtain ⟨r,c,hr,hc,he⟩ := (target n).exists_le_surfaceMeasure_ball (Nat.succ_pos _)
  have hz : (0 : Space (n+1)) ∈ (target n).boundary := by
    change (target n).ρ 0 = 0
    simp [target_def]
  let k := min r 1
  have hp : 0 < k := lt_min hr one_pos
  refine ⟨c*k^n,by positivity,fun a ha hu => ?_⟩
  have h₁ : k*a ≤ r := (mul_le_of_le_one_right hp.le hu).trans (min_le_left _ _)
  have h₂ : k*a ≤ a := mul_le_of_le_one_left ha.le (min_le_right _ _)
  rw [mul_assoc,← mul_pow]
  exact (he _ hz _ (mul_pos hp ha) h₁).trans (measureReal_mono (ball_subset_ball h₂))

lemma near_kernel {b : ℝ} (hb : 0 < b) {p y : W} (hp : ‖p‖ = b) (hy : ‖y‖ ≤ b) :
    1 / ((3:ℝ)^(n+1) * b^n) ≤ approxKernel b p y := by
  have he : b + ‖p-y‖ ≤ 3*b := by linarith [norm_sub_le p y]
  calc
    _ = b / (3*b)^(n+1) := by rw [mul_pow,pow_succ b];field_simp
    _ ≤ _ := div_le_div_of_nonneg_left hb.le (by positivity) (by gcongr)

lemma cap_average {a b c M : ℝ} (ha : 0 < a) (hab : a ≤ b) (hc : 0 < c) (hm : 0 ≤ M)
    (hl : c*a^n ≤ (target n).surfaceMeasure.real (ball 0 a)) {p : W} (hp : ‖p‖ = b)
    {u : W → ℝ} (hu : MemLp u 2 (target n).surfaceMeasure) (hn : ∀ y, 0 ≤ u y)
    (he : ∀ᵐ y ∂(target n).surfaceMeasure, y ∈ ball 0 a → M ≤ u y) :
    a^n*M ≤ b^n * ((3:ℝ)^(n+1) / c) *
      (∫ y, approxKernel b p y * u y ∂(target n).surfaceMeasure) := by
  have hb := ha.trans_le hab
  let μ := (target n).surfaceMeasure
  let K (y) := approxKernel b p y * u y
  have hK : Integrable K μ := (poissonKernel (n+1) b hb).row_int (hu.integrable (by norm_num)) p
  let e := 1 / ((3:ℝ)^(n+1)*b^n)
  have hv : 0 < e := by unfold e;positivity
  have hi : μ.real (ball 0 a) * (e*M) ≤ ∫ y, K y ∂μ := by
    rw [← smul_eq_mul,← setIntegral_const]
    refine le_trans (integral_mono_ae (integrable_const _) hK.integrableOn ?_)
      (setIntegral_le_integral hK (Eventually.of_forall fun y =>
        mul_nonneg (approx_nn hb _ _) (hn y)))
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae he] with y hy hh
    exact mul_le_mul (near_kernel hb hp ((mem_ball_zero_iff.mp hy).le.trans hab)) (hh hy) hm
      (approx_nn hb _ _)
  refine le_trans ?_ (mul_le_mul_of_nonneg_left
    ((mul_le_mul_of_nonneg_right hl (mul_nonneg hv.le hm)).trans hi) (by positivity))
  unfold e
  apply le_of_eq
  field_simp


end Half
end Covariance
end Para
end Szego.Geometry
