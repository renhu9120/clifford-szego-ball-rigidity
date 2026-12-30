import SzegoDomain.PoleCap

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

lemma scaled_mem (hn : 0 < n) {u : W → ℝ} (hu : MemLp u 2 (target n).surfaceMeasure) :
    MemLp (fun z : Fin n → ℝ => size (plane z)^n * u (chart z)) 2 := by
  have hi := hu.comp_measurePreserving (cayley_measure hn)
  have hc : Continuous (fun z : Fin n → ℝ => size (plane z)) :=
    ((continuous_const.add plane_cont).norm.inv₀
      fun z => norm_ne_zero_iff.mpr (move_ne (plane_mem z)))
  have hm := hi.aestronglyMeasurable.mono_ac plane_ac
  change AEStronglyMeasurable (fun z => u (chart z)) volume at hm
  rw [memLp_two_iff_integrable_sq_norm
    (show AEStronglyMeasurable (fun z : Fin n → ℝ => size (plane z)^n * u (chart z)) volume from
      (hc.pow _).aestronglyMeasurable.mul hm)]
  have he := (integrable_withDensity_iff area_cont.measurable.ennreal_ofReal
    (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp
    ((memLp_two_iff_integrable_sq_norm hi.aestronglyMeasurable).mp hi)
  have h (z : Z) : (size (plane z)^n)^2 = areaWeight z := by
    rw [size,areaWeight,weight,← inv_pow,← pow_mul,← pow_mul,mul_comm n]
  simpa only [Function.comp_apply,ENNReal.toReal_ofReal (area_pos _).le,
    norm_mul,mul_pow,Real.norm_of_nonneg (pow_nonneg (size_pos (plane_mem _)).le _),h,
    mul_comm (areaWeight _)] using he

theorem size_bound (hn : 0 < n) (hr : 1 < r)
    (h : HasConeBound (target n) (4*r) f) :
    ∃ v : (Fin n → ℝ) → ℝ, MemLp v 2 ∧
      ∀ᵐ z, ∀ x, Cone r z x → size x^n * ‖f (cayley x)‖ ≤ v z := by
  obtain ⟨u,hu,he⟩ := h
  obtain ⟨c,hc,hl⟩ := cap_lower n
  obtain ⟨_,_,H⟩ := poisson_maximal (target n) (Nat.succ_pos _)
  obtain ⟨g,hg,hg',_,hb⟩ := H (fun y => ‖u y‖) hu.norm (fun _ => norm_nonneg _)
  let C := (3:ℝ)^(n+1)/c
  have hC : 0 < C := by unfold C;positivity
  let G (p : W) := (1+r)^n * ‖u p‖ + C * (2*g p)
  have hm : MemLp G 2 (target n).surfaceMeasure :=
    (hu.norm.const_mul _).add ((hg.const_mul 2).const_mul _)
  refine ⟨_,scaled_mem hn hm,?_⟩
  filter_upwards [cayley_ae hn hb,cayley_ae hn he] with z hz hu'
  intro x hx
  have ha := size_pos (upper_sub hx.1)
  have hp := size_pos (plane_mem z)
  have hw : 0 < 1+r := by linarith
  change _ ≤ size (plane z)^n * G (chart z)
  unfold G
  rw [mul_add,← mul_assoc,← mul_assoc _ C, mul_comm _ ((1+r)^n),← mul_pow]
  by_cases hs : size (plane z) ≤ 2*size x
  · refine le_add_of_le_of_nonneg ?_ (mul_nonneg (by positivity) (mul_nonneg (by norm_num) (hg' _)))
    exact mul_le_mul (pow_le_pow_left₀ ha.le (cone_weight hx hr) n)
      ((hu' _ (cone_near hx hr hs)).trans (le_abs_self _)) (norm_nonneg _) (by positivity)
  · have hfar := lt_of_not_ge hs
    have hle : size x ≤ size (plane z) := by linarith
    have hi := cap_average ha hle hc (norm_nonneg (f (cayley x)))
      (hl _ ha (size_le (upper_sub hx.1))) (size_eq (plane_mem z))
      (u := fun y => ‖u y‖) hu.norm (fun _ => norm_nonneg _)
      (he.mono fun y hy hy' => (hy _ (cone_far hx hr hfar hy')).trans (le_abs_self _))
    refine le_add_of_nonneg_of_le (by positivity) (hi.trans ?_)
    exact mul_le_mul_of_nonneg_left (hz _ hp (size_le (plane_mem z))) (by positivity)


end Half
end Covariance
end Para
end Szego.Geometry
