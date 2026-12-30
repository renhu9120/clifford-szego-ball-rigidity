import SzegoDomain.JumpPairKernel
import SzegoDomain.TruncatedKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump
open Szego.Model KS NT
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p x y : Space d} {r t s R : ℝ}
variable {f g : Space d → Ops d}

lemma truncated_poisson (hd : 0 < d) (ht : 0 < t) (hs : 0 < s)
    (hz : offset D s p ∉ closure D.inner) {A : ℝ}
    (hA : ∀ y ∈ D.boundary,
      ‖(away p t).indicator (leftKernel D p) y - leftKernel D (offset D s p) y‖ ≤
        A * approxKernel s p y) (k : traceSpace D (coords d)) :
    sphereArea d * ‖cutLeft D t k.val p‖ ≤
      A * ∫ y, approxKernel s p y * ‖k.val y‖ ∂D.surfaceMeasure := by
  let z := offset D s p
  have h0 : rawCauchy D k.val z = 0 := raw_outside D hd (h := k) EventuallyEq.rfl hz
  have hf := (Lp.memLp k.val).integrable (by norm_num)
  have h1 := (integrable_indicator_iff (away_meas p t)).mpr (left_int ht hf p)
  have h2 := raw_integrable D k.val (show z ∉ D.boundary from fun hy => hz (wall_closure D hy))
  have h3 := (poissonKernel d s hs).row_int hf.norm p
  rw [← Real.norm_of_nonneg (sphereArea_pos hd).le,← norm_smul,cutLeft,
    smul_inv_smul₀ (sphereArea_pos hd).ne',← integral_indicator (away_meas p t),
    ← sub_zero (∫ y, _ ∂D.surfaceMeasure),← h0,rawCauchy,
    ← integral_sub h1 h2,← integral_const_mul]
  apply norm_integral_le_of_norm_le (h3.const_mul _)
  filter_upwards [D.ae_mem_boundary] with y hy
  change ‖(away p t).indicator (fun x => leftKernel D p x * k.val x) y -
    leftKernel D z y * k.val y‖ ≤ A * (approxKernel s p y * ‖k.val y‖)
  rw [indicator_mul_left,← sub_mul,← mul_assoc]
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hA _ hy) (norm_nonneg _))

def HasMajorant (D : SmoothDomain d) (C : ℝ) (f : V → Ops d) :=
  ∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧ (∀ p, 0 ≤ g p) ∧
    (∫ p, g p^2 ∂D.surfaceMeasure) ≤ C * (∫ p, ‖f p‖^2 ∂D.surfaceMeasure) ∧
    ∀ᵐ p ∂D.surfaceMeasure, ∀ t : ℝ, 0 < t → ‖cutLeft D t f p‖ ≤ g p

theorem truncated_hardy (D : SmoothDomain d) (hd : 0 < d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ k : traceSpace D (coords d), HasMajorant D C k.val := by
  obtain ⟨A,hA,h⟩ := truncated_comparison D hd
  obtain ⟨B,hB,hb⟩ := poisson_maximal D hd
  have hσ := sphereArea_pos hd
  let T := 2*A/sphereArea d
  have hT : 0 ≤ T := by unfold T;positivity
  refine ⟨T^2*B,by positivity,fun k => ?_⟩
  obtain ⟨g,hg,hg₀,hg₁,hg₂⟩ := hb _ (Lp.memLp k.val).norm (fun _ => norm_nonneg _)
  refine ⟨fun p => T*g p,hg.const_mul _,fun p => mul_nonneg hT (hg₀ p),?_,?_⟩
  · simp_rw [mul_pow]
    rw [integral_const_mul,mul_assoc]
    exact mul_le_mul_of_nonneg_left hg₁ (sq_nonneg _)
  · filter_upwards [D.ae_mem_boundary,hg₂] with p hp he
    intro t ht
    obtain ⟨s,hs,hs',hh⟩ := h t ht
    obtain ⟨hz,hu⟩ := hh p hp
    have hw := (truncated_poisson hd ht hs hz hu k).trans
      (mul_le_mul_of_nonneg_left (he _ hs hs') hA)
    unfold T
    rw [div_mul_eq_mul_div,le_div_iff₀' hσ]
    linarith


end Szego.Geometry.Jump
