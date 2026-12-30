import SzegoDomain.FluxTail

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {J : Space (n+1) → Space (n+1) →L[ℝ] E} {s : ℝ}

omit [CompleteSpace E] in
lemma vertical_bound (c : Cut n) (hs : 0 < s) {v : W} (hv : ‖v‖ = 1)
    {M : ℝ} (hm : 0 ≤ M)
    (hj : ∀ t : ℝ, 0 < t → ‖J (lineAt 0 z t) v‖ ≤ size (lineAt 0 z t)^n * M) :
    ‖verticalError c s v J z‖ ≤ 2*c.C * (min (size (plane z)^n) (s^n) * M) := by
  let K (t) := (upper n).indicator (errorTerm c s v J) (lineAt 0 z t)
  have he : (Ioc 0 (2/s)).indicator K = K := by
    funext t
    by_cases h : t ∈ Ioc 0 (2/s)
    · exact indicator_of_mem h _
    rw [indicator_of_notMem h]
    by_cases ht : 0 < t
    · have hh := (div_lt_iff₀' hs).mp (lt_of_not_ge fun hu => h ⟨ht,hu⟩)
      have hi : 2 < s * ‖lineAt 0 z t‖ :=
        hh.trans_le (mul_le_mul_of_nonneg_left ((le_abs_self t).trans (line_lower _ _ _)) hs.le)
      have hx : lineAt 0 z t ∈ upper n := by change 0 < lineAt 0 z t 0; rwa [line_coord]
      unfold K
      rw [indicator_of_mem hx,errorTerm,c.grad_zero hs (Or.inr hi),zero_smul]
    · exact (indicator_of_notMem (show lineAt 0 z t ∉ upper n by
        change ¬ 0 < lineAt 0 z t 0;rwa [line_coord]) _).symm
  change ‖∫ t, K t‖ ≤ _
  rw [← he,integral_indicator measurableSet_Ioc]
  let B := min (size (plane z)^n) (s^n) * M
  have hC := c.pos
  have hB : 0 ≤ B := by have := size_pos (plane_mem z); unfold B; positivity
  refine le_trans (norm_setIntegral_le_of_norm_le_const (C := s*c.C*B)
    (measure_Ioc_lt_top) ?_) ?_
  · intro t ht
    have hx : lineAt 0 z t ∈ upper n := by change 0 < lineAt 0 z t 0; rw [line_coord];exact ht.1
    unfold K
    rw [indicator_of_mem hx,errorTerm,norm_smul]
    by_cases hh : s*‖lineAt 0 z t‖ < 1
    · rw [c.grad_zero hs (Or.inl hh),norm_zero,zero_mul]; positivity
    have h₁ := size_tail hx hs (le_of_not_gt hh)
    have h₂ := size_vertical ht.1.le z
    have h₃ := (size_pos (upper_sub hx)).le
    exact mul_le_mul (c.grad_bound hs _ v hv) ((hj t ht.1).trans
      (mul_le_mul_of_nonneg_right (le_min (pow_le_pow_left₀ h₃ h₂ _) (pow_le_pow_left₀ h₃ h₁ _))
        hm)) (norm_nonneg _) (by positivity)
  · rw [Real.volume_real_Ioc,sub_zero,max_eq_left (by positivity)]
    unfold B
    apply le_of_eq
    field_simp

omit [CompleteSpace E] in
theorem error_vanish (hn : 0 < n) (c : Cut n) {v : W} (hv : ‖v‖ = 1)
    (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x)
    {M : (Fin n → ℝ) → ℝ} (hm : ∀ z, 0 ≤ M z)
    (hi : Integrable (fun z => size (plane z)^n * M z))
    (hb : ∀ᵐ z, ∀ t : ℝ, 0 < t → ‖J (lineAt 0 z t) v‖ ≤ size (lineAt 0 z t)^n * M z) :
    Tendsto (fun j => ∫ x in upper n, errorTerm c (scaleTime j) v J x) atTop (𝓝 0) := by
  have hh (j) := error_fubini c (scale_pos j) v hj
  have hc := c.pos
  have he := tendsto_integral_of_dominated_convergence
    (F := fun j => verticalError c (scaleTime j) v J) (f := fun _ => 0)
    (fun z => 2*c.C * (size (plane z)^n * M z))
    (fun j => (hh j).1.aestronglyMeasurable) (hi.const_mul _) (by
      intro j
      filter_upwards [hb] with z hz
      exact (vertical_bound c (scale_pos j) hv (hm z) hz).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_left _ _) (hm z))
          (by positivity))) (by
      filter_upwards [hb] with z hz
      have ht := (((tendsto_nhdsWithin_iff.mp scale_limit).1.pow n).mul_const (M z)).const_mul
        (2*c.C)
      rw [zero_pow hn.ne',zero_mul,mul_zero] at ht
      refine squeeze_zero_norm (fun j => ?_) ht
      exact (vertical_bound c (scale_pos j) hv (hm z) hz).trans
        (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (min_le_right _ _) (hm z))
          (by positivity)))
  rw [integral_zero] at he
  exact he.congr' (Eventually.of_forall fun j => (hh j).2.symm)


end Half
end Covariance
end Para
end Szego.Geometry
