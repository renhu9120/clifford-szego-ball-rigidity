import SzegoDomain.OffPatch

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def taper (r : ℝ) (p y : V) := min 1 (max (2-‖y-p‖/r) 0)

lemma taper_range (r : ℝ) (p y : V) : taper r p y ∈ Icc (0:ℝ) 1 :=
  ⟨le_min zero_le_one (le_max_right _ _),min_le_left _ _⟩

lemma taper_one {r : ℝ} (hr : 0 < r) {p y : V} (h : y ∈ ball p r) : taper r p y = 1 := by
  rw [mem_ball,dist_eq_norm] at h
  have he : ‖y-p‖/r < 1 := (div_lt_one hr).mpr h
  exact min_eq_left (le_trans (by linarith : 1 ≤ 2-‖y-p‖/r) (le_max_left _ _))

lemma taper_support {r : ℝ} (hr : 0 < r) {p y : V} (h : taper r p y ≠ 0) : ‖y-p‖ < 2*r := by
  by_contra! he
  have hv := (le_div_iff₀ hr).mpr he
  apply h
  rw [taper,max_eq_right (by linarith : 2-‖y-p‖/r ≤ 0),min_eq_right zero_le_one]

lemma taper_lip {r : ℝ} (hr : 0 < r) (p x y : V) :
    |taper r p x - taper r p y| ≤ ‖x-y‖/r := by
  have step (a b : ℝ) :
      |min 1 (max a 0) - min 1 (max b 0)| ≤ |a-b| := by
    rcases le_total a b with h|h
    · rw [abs_of_nonpos (sub_nonpos.mpr h)]
      apply abs_le.mpr
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
    · rw [abs_of_nonneg (sub_nonneg.mpr h)]
      apply abs_le.mpr
      simp only [min_def,max_def]
      split_ifs <;> constructor <;> linarith
  apply (step _ _).trans
  rw [sub_sub_sub_cancel_left,← sub_div,abs_div,abs_of_pos hr]
  have h := abs_norm_sub_norm_le (y-p) (x-p)
  rw [sub_sub_sub_cancel_right,norm_sub_rev y x] at h
  exact div_le_div_of_nonneg_right h hr.le

def nearPart (f : V → Ops d) (p : V) (r : ℝ) (x : V) := taper r p x • f x

lemma near_bound {D : SmoothDomain d} {p : V} (hp : p ∈ D.boundary)
    {f : V → Ops d} (hz : f p = 0) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖f x-f y‖ ≤ L * ‖x-y‖)
    {r : ℝ} (hr : 0 < r) {x : V} (hx : x ∈ D.boundary) :
    ‖nearPart f p r x‖ ≤ 2*L*r := by
  unfold nearPart
  by_cases h : taper r p x = 0
  · rw [h,zero_smul,norm_zero];positivity
  have hb := taper_support hr h
  have he := hl x hx p hp
  rw [hz,sub_zero] at he
  rw [norm_smul,Real.norm_of_nonneg (taper_range _ _ _).1]
  refine (mul_le_of_le_one_left (norm_nonneg _) (taper_range _ _ _).2).trans ?_
  linarith [mul_le_mul_of_nonneg_left hb.le hL]

lemma near_lip {D : SmoothDomain d} {p : V} (hp : p ∈ D.boundary)
    {f : V → Ops d} (hz : f p = 0) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖f x-f y‖ ≤ L * ‖x-y‖)
    {r : ℝ} (hr : 0 < r) {x y : V} (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖nearPart f p r x - nearPart f p r y‖ ≤ 3*L*‖x-y‖ := by
  have aux (u v : V) (hu : u ∈ D.boundary) (hv : v ∈ D.boundary)
      (hh : taper r p u ≠ 0) :
      ‖nearPart f p r u - nearPart f p r v‖ ≤ 3*L*‖u-v‖ := by
    have h0 := hl u hu p hp
    rw [hz,sub_zero] at h0
    have he := h0.trans (mul_le_mul_of_nonneg_left (taper_support hr hh).le hL)
    have eq : nearPart f p r u - nearPart f p r v =
        (taper r p u - taper r p v) • f u + taper r p v • (f u-f v) := by
      unfold nearPart;module
    rw [eq]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (taper_range _ _ _).1]
    have h1 := mul_le_mul (taper_lip hr p u v) he (norm_nonneg _) (by positivity)
    have h2 := mul_le_mul (taper_range r p v).2 (hl u hu v hv) (norm_nonneg _) zero_le_one
    rw [show ‖u-v‖/r*(L*(2*r)) = 2*L*‖u-v‖ by field_simp] at h1
    linarith
  by_cases he : taper r p x = 0
  · by_cases he' : taper r p y = 0
    · simp only [nearPart,he,he',zero_smul,sub_zero,norm_zero];positivity
    · rw [norm_sub_rev,norm_sub_rev x y];exact aux y x hy hx he'
  exact aux x y hx hy he

end KS
end Szego.Geometry
