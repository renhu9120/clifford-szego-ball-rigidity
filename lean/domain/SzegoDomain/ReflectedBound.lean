import SzegoDomain.HolderTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma gap_norm {a b : ℝ} (ha : 0 < a) (hab : a ≤ b) (d : ℕ) :
    |1/a^d - 1/b^d| * b ≤ (2*d) * |a-b| * (1/a^d) := by
  have hb := ha.trans_le hab
  have h := ratio_bound (div_nonneg ha.le hb.le) ((div_le_one hb).mpr hab) d
  have e : (1-(a/b)^2)*b ≤ 2*(b-a) := by
    rw [div_pow]
    field_simp
    nlinarith [sq_nonneg (b-a)]
  have h' := mul_le_mul_of_nonneg_right h hb.le
  rw [abs_of_nonneg (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos ha _)
    (pow_le_pow_left₀ ha.le hab _))),abs_of_nonpos (sub_nonpos.mpr hab)]
  calc
    _ = ((1-(a/b)^d)*b)*(1/a^d) := by rw [div_pow];field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_right (by
      linarith only [h',mul_le_mul_of_nonneg_left e (Nat.cast_nonneg d : 0 ≤ (d:ℝ))]) (by positivity)

lemma gap_either {a b t R : ℝ} (ht : |a-b| ≤ t) (hr : 0 < R)
    (ha : R ≤ a) (hb : R ≤ b) (d : ℕ) :
    |1/a^d - 1/b^d| * b ≤ (2*d)*t*(1/R^d) := by
  have ht' := (abs_nonneg _).trans ht
  have ha' := hr.trans_le ha
  have hb' := hr.trans_le hb
  rcases le_total a b with h|h
  · refine (gap_norm (hr.trans_le ha) h d).trans ?_
    gcongr
  · refine (mul_le_mul_of_nonneg_left h (abs_nonneg _)).trans ?_
    rw [abs_sub_comm]
    refine (gap_norm (hr.trans_le hb) h d).trans ?_
    rw [abs_sub_comm b a]
    gcongr

lemma fundamental_bound {x z y : V} {t R : ℝ} (ht : ‖x-z‖ ≤ t) (hr : 0 < R)
    (ha : R ≤ ‖y-x‖) (hb : R ≤ ‖y-z‖) :
    ‖cauchy (coords d) d x y - cauchy (coords d) d z y‖ ≤
      ‖coords d‖ * (1+2*d) * t * (1/R^d) := by
  let a := 1/‖y-x‖^d
  let b := 1/‖y-z‖^d
  have h := abs_norm_sub_norm_le (y-x) (y-z)
  rw [show y-x-(y-z)=z-x by abel,norm_sub_rev z x] at h
  have hg : |a-b| * ‖y-z‖ ≤ 2*d*t*(1/R^d) := gap_either (h.trans ht) hr ha hb d
  have e {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (u v : B) :
      a • u - b • v = a • (u-v) + (a-b) • v := by rw [smul_sub,sub_smul];abel
  rw [cauchy,cauchy,← one_div,← one_div,e (coords d (y-x)) (coords d (y-z)),← map_sub,
    show y-x-(y-z)=z-x by abel]
  have ha' : a ≤ 1/R^d := by unfold a;gcongr
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by unfold a;positivity : 0 ≤ a),Real.norm_eq_abs]
  have h1 := (coords d).le_opNorm (z-x)
  rw [norm_sub_rev z x] at h1
  have h2 := mul_le_mul ha' (h1.trans (mul_le_mul_of_nonneg_left ht (norm_nonneg _)))
    (norm_nonneg _) (by positivity)
  have h3 := mul_le_mul_of_nonneg_left ((coords d).le_opNorm (y-z)) (abs_nonneg (a-b))
  linarith only [h2,h3,mul_le_mul_of_nonneg_left hg (norm_nonneg (coords d))]

def reflectionBound (d : ℕ) (α : ℝ) :=
  ‖coords d‖ * (1+2*d) * 2 * 3^d * ‖coords d‖ * (2:ℝ)^α

lemma distance_power {t R α β : ℝ} (ht : 0 < t) (hR : t ≤ R) (hb : β < 1) (d : ℕ) :
    t * (1 / R^d) * R^α ≤ t^β * R^(-((d:ℝ)-1-α+β)) := by
  have hp := ht.trans_le hR
  calc
    _ = t^β * t^(1-β) * R^(α-(d:ℝ)) := by
      rw [← Real.rpow_add ht,show β+(1-β)=1 by ring,Real.rpow_one,Real.rpow_sub hp,
        Real.rpow_natCast]
      ring
    _ ≤ t^β * R^(1-β) * R^(α-(d:ℝ)) := by gcongr
    _ = _ := by rw [mul_assoc,← Real.rpow_add hp];congr 2;ring

end KS
end Szego.Geometry
