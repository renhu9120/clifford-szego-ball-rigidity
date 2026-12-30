import SzegoDomain.RegularizedFamily

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

def relError (t : ℝ) (x y : V) := t/(‖x-y‖^2+t)

lemma rel_nn {t : ℝ} (ht : 0 < t) (x y : V) : 0 ≤ relError t x y :=
  by unfold relError;positivity

lemma weight_power {u : ℝ} (hu : 0 < u) (d : ℕ) :
    (u^2)^(-(d:ℝ)/2) = 1/u^d := by
  rw [show -(d:ℝ)/2 = -(d/2 : ℝ) by ring,Real.rpow_neg (by positivity),
    ← Real.rpow_natCast u 2,← Real.rpow_mul hu.le,
    show (↑(2:ℕ) : ℝ) * (d/2 : ℝ) = d by push_cast;ring,Real.rpow_natCast,one_div]

lemma power_error {t u : ℝ} (ht : 0 < t) (hu : 0 < u) (d : ℕ) :
    |(u^2+t)^(-(d:ℝ)/2) - 1/u^d| ≤ d * (t/(u^2+t)) * (1/u^d) := by
  let v := Real.sqrt (u^2+t)
  have hv : v^2 = u^2+t := Real.sq_sqrt (by positivity)
  have hp : 0 < v := Real.sqrt_pos.mpr (by positivity)
  have hl : u ≤ v := (sq_le_sq₀ hu.le hp.le).mp (by linarith)
  have h := ratio_bound (div_nonneg hu.le hp.le) ((div_le_one hp).mpr hl) d
  rw [div_pow u v 2,hv,show 1-u^2/(u^2+t) = t/(u^2+t) by field_simp;ring] at h
  conv_lhs => rw [← hv,weight_power hp,abs_sub_comm,abs_of_nonneg
    (sub_nonneg.mpr (one_div_le_one_div_of_le (pow_pos hu _) (pow_le_pow_left₀ hu.le hl d)))]
  rw [show 1/u^d-1/v^d = (1-(u/v)^d)*(1/u^d) by rw [div_pow];field_simp]
  exact mul_le_mul_of_nonneg_right h (by positivity)

lemma regular_factor {f : V × V → ℝ} {x y : V} {C t : ℝ} (ht : 0 < t)
    (hne : x ≠ y) (h : ‖f (x,y)‖ ≤ C * ‖x-y‖^2) :
    ‖regularPower (-1) t f (x,y)‖ ≤ C ∧
    ‖regularPower (-1) t f (x,y) - regularPower (-1) 0 f (x,y)‖ ≤ C * relError t x y := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have hc : 0 ≤ C := nonneg_of_mul_nonneg_left ((norm_nonneg _).trans h) (by positivity)
  simp only [regularPower,radiusSq,Real.rpow_neg_one,add_zero,smul_eq_mul,relError]
  constructor
  · rw [norm_mul,Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity)]
    linarith [mul_nonneg ht.le hc]
  · have h' := one_div_le_one_div_of_le (by positivity : 0 < ‖x-y‖^2)
      (le_add_of_nonneg_right ht.le)
    simp only [one_div] at h'
    rw [← sub_mul,norm_mul,Real.norm_eq_abs,abs_of_nonpos (sub_nonpos.mpr h')]
    refine (mul_le_mul_of_nonneg_left h (by linarith)).trans ?_
    exact le_of_eq (by field_simp;ring)

lemma core_estimate {A : V × V → Ops d} {x y : V} {C t : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hne : x ≠ y) (h : ‖A (x,y)‖ ≤ C * ‖x-y‖^2) :
    ‖regularPower (-(d:ℝ)/2) 0 A (x,y)‖ ≤ C * newton x y d ∧
    ‖regularPower (-(d:ℝ)/2) t A (x,y) - regularPower (-(d:ℝ)/2) 0 A (x,y)‖ ≤
      (d*C) * relError t x y * newton x y d := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  have e : 1/‖x-y‖^d * (C*‖x-y‖^2) = C * newton x y d := by
    rw [newton,show ‖x-y‖^d = ‖x-y‖^(d-2)*‖x-y‖^2 by rw [←pow_add,Nat.sub_add_cancel hd]]
    field_simp
  have hd' (a b : ℝ) (v : Ops d) : a • v - b • v = (a-b) • v := (sub_smul _ _ _).symm
  simp only [regularPower,radiusSq,add_zero,weight_power hp]
  constructor
  · rw [norm_smul,Real.norm_of_nonneg (by positivity)]
    exact (mul_le_mul_of_nonneg_left h (by positivity)).trans_eq e
  · rw [hd',norm_smul,Real.norm_eq_abs]
    refine (mul_le_mul (power_error ht hp d) h (norm_nonneg _) (by positivity)).trans ?_
    rw [mul_assoc (_ * _),e]
    unfold relError
    exact le_of_eq (by ring)


lemma family_factor_bound {a b M C R q : ℝ} {u v : Ops d}
    (hM : 0 ≤ M) (hC : 0 ≤ C) (hr : 0 ≤ R) (hq : 0 ≤ q)
    (ha : ‖a‖ ≤ M) (hb : ‖b‖ ≤ M) (he : ‖a-b‖ ≤ M*q)
    (hu : ‖u‖ ≤ C*R) (hv : ‖v-u‖ ≤ C*q*R) :
    ‖a • u‖ ≤ 2*M*C*R ∧ ‖b • v - a • u‖ ≤ 2*M*C*q*R := by
  constructor
  · rw [norm_smul]
    refine (mul_le_mul ha hu (norm_nonneg _) hM).trans ?_
    linarith [show 0 ≤ M*C*R by positivity]
  · rw [show b • v - a • u = b • (v-u) + (b-a) • u by module]
    refine (norm_add_le _ _).trans ?_
    rw [norm_smul,norm_smul,norm_sub_rev b a]
    linarith only [mul_le_mul hb hv (norm_nonneg _) hM,
      mul_le_mul he hu (norm_nonneg _) (by positivity)]

theorem WeakFamily.bound {K : Family d} (h : WeakFamily d K) (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (t : ℝ), 0 < t → ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, x ≠ y →
      ‖K 0 (x,y)‖ ≤ C*newton x y d ∧ ‖K t (x,y) - K 0 (x,y)‖ ≤ C*relError t x y*newton x y d := by
  induction h with
  | core A h =>
    obtain ⟨C,hC,hb⟩ := h.control D
    refine ⟨C+d*C,by positivity,?_⟩
    intro t ht x hx y hy hn
    obtain ⟨h1,h2⟩ := core_estimate hd ht hn (hb x hx y hy)
    have hr : 0 ≤ newton x y d := by unfold newton;positivity
    have hq := rel_nn ht x y
    exact ⟨h1.trans (by gcongr;exact le_add_of_nonneg_right (by positivity)),
      h2.trans (by gcongr;exact le_add_of_nonneg_left hC)⟩
  | @add K L hk hl ih ig =>
    obtain ⟨A,ha,h⟩ := ih
    obtain ⟨B,hb,g⟩ := ig
    refine ⟨A+B,by positivity,?_⟩
    intro t ht x hx y hy hn
    obtain ⟨h1,h2⟩ := h t ht x hx y hy hn
    obtain ⟨g1,g2⟩ := g t ht x hx y hy hn
    rw [add_sub_add_comm,add_mul,add_mul A,add_mul]
    exact ⟨(norm_add_le _ _).trans (add_le_add h1 g1),
      (norm_add_le _ _).trans (add_le_add h2 g2)⟩
  | @factor A h K hk ih =>
    obtain ⟨M,hm,hb⟩ := h.control D
    obtain ⟨C,hc,hk'⟩ := ih
    refine ⟨2*M*C,by positivity,?_⟩
    intro t ht x hx y hy hn
    obtain ⟨e1,e2⟩ := regular_factor ht hn (hb x hx y hy)
    obtain ⟨h1,h2⟩ := hk' t ht x hx y hy hn
    have h0 : ‖regularPower (-1) 0 A (x,y)‖ ≤ M := by
      have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
      simp only [regularPower,radiusSq,Real.rpow_neg_one,add_zero,smul_eq_mul,norm_mul]
      rw [Real.norm_of_nonneg (by positivity),inv_mul_le_iff₀ (by positivity),mul_comm]
      exact hb x hx y hy
    rw [norm_sub_rev] at e2
    exact family_factor_bound hm hc (by unfold newton;positivity) (rel_nn ht x y) h0 e1 e2 h1 h2

end KS
end Szego.Geometry
