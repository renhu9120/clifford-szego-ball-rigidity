import Szego.Rolling

/-! Two-sided normal limits of the constant-density double layer.
The odd singularity is cancelled before passing to the limit. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {x y t s r C : ℝ}

lemma ratio_bound (hx : 0 ≤ x) (hy : x ≤ 1) (d : ℕ) :
    1 - x^d ≤ d * (1-x^2) := by
  have z := one_add_mul_le_pow (show -2 ≤ x-1 by linarith) d
  rw [show 1 + (x-1) = x by ring] at z
  have h := mul_le_mul_of_nonneg_left (show x^2 ≤ x by nlinarith) (Nat.cast_nonneg d : 0 ≤ (d : ℝ))
  linarith

lemma reciprocal_gap_one (hx : 0 < x) (ht : 0 ≤ t) (hxy : x ≤ y) (hty : t ≤ y)
    (hC : 0 ≤ C) (h : y^2 - x^2 ≤ t*C) (d : ℕ) :
    t * (1/x^d - 1/y^d) ≤ d*C / x^d := by
  have hy := hx.trans_le hxy
  have hr := ratio_bound (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy) d
  have hb : t * (1 - (x/y)^2) ≤ C := by
    rw [div_pow]
    have he := mul_le_mul_of_nonneg_left h ht
    have hi := mul_le_mul_of_nonneg_right (pow_le_pow_left₀ ht hty 2) hC
    field_simp
    nlinarith
  calc
    _ = t * (1 - (x/y)^d) / x^d := by rw [div_pow]; field_simp
    _ ≤ (d:ℝ)*C / x^d := by
      apply div_le_div_of_nonneg_right _ (pow_pos hx _).le
      exact (mul_le_mul_of_nonneg_left hr ht).trans
        (by rw [mul_left_comm]; exact mul_le_mul_of_nonneg_left hb (Nat.cast_nonneg d))

lemma gap_small_first (hs : 0 < s) (ht : 0 < t) (hC : 0 ≤ C)
    (hx : t ≤ x) (hxy : x ≤ y) (hsx : s ≤ 2*x)
    (h : y^2 - x^2 ≤ 4*t*C*s^2) (hd : 2 ≤ d) :
    t * |1/x^d - 1/y^d| ≤ (4*d*C) * (2:ℝ)^d * (1 / s^(d-2)) := by
  have hx' := ht.trans_le hx
  rw [abs_of_nonneg (sub_nonneg.mpr
    (one_div_le_one_div_of_le (pow_pos hx' _) (pow_le_pow_left₀ hx'.le hxy _)))]
  have he := reciprocal_gap_one hx' ht.le hxy (hx.trans hxy) (C := 4*C*s^2)
    (by positivity) (by linarith) d
  refine he.trans ?_
  have hr : s / 2 ≤ x := by linarith
  calc
    _ ≤ d*(4*C*s^2)/(s/2)^d :=
      div_le_div_of_nonneg_left (by positivity) (by positivity) (pow_le_pow_left₀ (by positivity) hr _)
    _ = _ := by
      rw [div_pow,show s^d = s^2 * s^(d-2) by rw [← pow_add, Nat.add_sub_of_le hd]]
      field_simp

lemma angle_term (hs : 0 < s) (hC : 0 ≤ C)
    (hx : s ≤ 2*x) {u : ℝ} (hu : |u| ≤ C*s^2) (hd : 2 ≤ d) :
    |u / x^d| ≤ C * 2^d * (1 / s^(d-2)) := by
  have hx' : 0 < x := by linarith
  rw [abs_div, abs_of_pos (pow_pos hx' _)]
  calc
    _ ≤ C*s^2 / (s/2)^d := by
      gcongr
      linarith
    _ = _ := by
      rw [div_pow,show s^d = s^2 * s^(d-2) by rw [← pow_add,Nat.add_sub_of_le hd]]
      field_simp

lemma even_bound (hs : 0 < s) (ht : 0 < t) (hC : 0 ≤ C)
    (hx : t ≤ x) (hy : t ≤ y) (hsx : s ≤ 2*x) (hsy : s ≤ 2*y)
    (h : |x^2 - y^2| ≤ 4*t*C*s^2)
    {u v : ℝ} (hu : |u| ≤ C*s^2) (hv : |v| ≤ 1) (hd : 2 ≤ d) :
    |(u+t*v)/x^d + (u-t*v)/y^d| ≤
      ((2+4*d)*C*2^d) * (1 / s^(d-2)) := by
  have hg : t * |1/x^d - 1/y^d| ≤ 4*d*C*2^d * (1/s^(d-2)) := by
    rcases le_total x y with l|l
    · exact gap_small_first hs ht hC hx l hsx (by linarith [(abs_le.mp h).1]) hd
    · rw [abs_sub_comm]
      exact gap_small_first hs ht hC hy l hsy (abs_le.mp h).2 hd
  rw [show (u+t*v)/x^d + (u-t*v)/y^d =
    u/x^d + u/y^d + v*(t*(1/x^d - 1/y^d)) by ring]
  refine (abs_add_le _ _).trans ?_
  have h1 := abs_add_le (u/x^d) (u/y^d)
  have h2 : |v*(t*(1/x^d - 1/y^d))| ≤ 4*d*C*2^d * (1/s^(d-2)) := by
    rw [abs_mul,abs_mul,abs_of_pos ht]
    exact (mul_le_of_le_one_left (by positivity) hv).trans hg
  linarith [angle_term hs hC hsx hu hd,angle_term hs hC hsy hu hd]

end Szego.Geometry
