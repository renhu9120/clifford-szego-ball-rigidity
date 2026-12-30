import SzegoDomain.ContinuousTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def numerator (D : SmoothDomain d) (x y : V) :=
  coords d (x-y) * normalMatrix D y + normalMatrix D x * coords d (x-y)

lemma kernel_numerator (D : SmoothDomain d) (x y : V) :
    kernelSum D 0 x y = (1 / ‖x-y‖^d) • numerator D x y := by
  simp only [kernelSum,shiftVector,qdist,offset,zero_smul,add_zero,map_smul,
    smul_mul_assoc,mul_smul_comm,numerator,smul_add]

lemma numerator_sub (D : SmoothDomain d) (x z y : V) :
    numerator D x y - numerator D z y =
    coords d (x-z) * (normalMatrix D y - normalMatrix D x) +
    (normalMatrix D x - normalMatrix D z) * coords d (z-y) +
    (2 * ⟪D.normal x,x-z⟫) • (1 : Ops d) := by
  rw [← cliff_anti (axes_frame d)]
  unfold numerator normalMatrix
  rw [show x-y=x-z+(z-y) by abel,map_add,add_mul,mul_add,sub_mul,mul_sub]
  abel

lemma normal_lipschitz {D : SmoothDomain d} {r : ℝ} (s : Rolling D.inner D.normal r)
    {x y : V} (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) :
    ‖normalMatrix D x - normalMatrix D y‖ ≤ ‖coords d‖ * (r⁻¹*‖x-y‖) := by
  rw [normalMatrix,normalMatrix,← map_sub]
  exact ((coords d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
    (s.normal_lip (by rwa [D.frontier_inner]) (by rwa [D.frontier_inner])) (norm_nonneg _))

def numeratorFactor (d : ℕ) (r : ℝ) :=
  3*‖coords d‖^2*r⁻¹ + 2*(2*r)⁻¹*‖(1:Ops d)‖

lemma numerator_lip {D : SmoothDomain d} {r : ℝ} (s : Rolling D.inner D.normal r)
    {x z y : V} (hx : x ∈ D.boundary) (hz : z ∈ D.boundary) (hy : y ∈ D.boundary)
    (ht : 2*‖x-z‖ ≤ ‖x-y‖) :
    ‖numerator D x y - numerator D z y‖ ≤ numeratorFactor d r * ‖x-z‖ * ‖x-y‖ := by
  have hR := s.pos
  have hc := s.chord D.isOpen_inner (show x ∈ frontier D.inner by rwa [D.frontier_inner])
    (show z ∈ frontier D.inner by rwa [D.frontier_inner])
  rw [← neg_sub x z,inner_neg_right,abs_neg,norm_neg] at hc
  have hl : ‖z-y‖ ≤ 2*‖x-y‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub z x y
    rw [norm_sub_rev z x] at h
    linarith [norm_nonneg (x-z)]
  have h1 := normal_lipschitz s hy hx
  rw [norm_sub_rev y x] at h1
  have hb := ((coords d).le_opNorm (z-y)).trans (mul_le_mul_of_nonneg_left hl (norm_nonneg _))
  have hu := (norm_mul_le _ _).trans
    (mul_le_mul ((coords d).le_opNorm (x-z)) h1 (norm_nonneg _) (by positivity))
  have hv := (norm_mul_le _ _).trans
    (mul_le_mul (normal_lipschitz s hx hz) hb (norm_nonneg _) (by positivity))
  have he : ‖(2 * ⟪D.normal x,x-z⟫) • (1 : Ops d)‖ ≤
      (2 * ((2*r)⁻¹*(‖x-z‖*‖x-y‖))) * ‖(1 : Ops d)‖ := by
    rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    have hl' : ‖x-z‖^2 ≤ ‖x-z‖*‖x-y‖ := by
      rw [sq]
      exact mul_le_mul_of_nonneg_left (by linarith [norm_nonneg (x-z)]) (norm_nonneg _)
    gcongr
    exact hc.trans (mul_le_mul_of_nonneg_left hl' (by positivity))
  rw [numerator_sub]
  refine (norm_add_le _ _).trans ((add_le_add ((norm_add_le _ _).trans (add_le_add hu hv)) he).trans ?_)
  unfold numeratorFactor
  exact le_of_eq (by ring)

lemma numerator_bound {D : SmoothDomain d} (hd : 2 ≤ d) {C : ℝ}
    {x y : V} (hn : x ≠ y)
    (h : ‖kernelSum D 0 x y‖ ≤ C * newton x y d) :
    ‖numerator D x y‖ ≤ C * ‖x-y‖^2 := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [kernel_numerator,norm_smul,Real.norm_of_nonneg (by positivity),newton,
    show ‖x-y‖^d = ‖x-y‖^(d-2)*‖x-y‖^2 by rw [← pow_add,Nat.sub_add_cancel hd]] at h
  field_simp at h
  rwa [mul_comm C]

lemma inverse_gap {a b t : ℝ} (ha : 0 < a) (hb : 0 < b) (ht : 0 ≤ t)
    (he : |a-b| ≤ t) (ht' : 2*t ≤ a) (hd : 0 < d) :
    |1/a^d - 1/b^d| * b^2 ≤ (3*d*2^d)*t*(1/a^(d-1)) := by
  have hr := abs_le.mp he
  have heq : 3*d*t*a*(1/(a/2)^d) = 3*d*2^d*t*(1/a^(d-1)) := by
    rw [div_pow,show a^d = a^(d-1)*a by rw [← pow_succ,Nat.sub_add_cancel hd]]
    field_simp
  rw [← heq]
  have hle (x y : ℝ) (hp : 0 < x) (hxy : x ≤ y) (hu : a/2 ≤ x)
      (hs : y^2-x^2 ≤ 3*t*a) :
      (1/x^d - 1/y^d)*y^2 ≤ 3*d*t*a*(1/(a/2)^d) := by
    have hq := hp.trans_le hxy
    have h := power_gap hp hxy (L := 3*t*a/y^2) (by rwa [div_mul_cancel₀ _ (by positivity)]) d
    refine (mul_le_mul_of_nonneg_right h (sq_nonneg _)).trans ?_
    calc
      _ = 3*d*t*a*(1/x^d) := by field_simp
      _ ≤ _ := by gcongr
  rcases le_total a b with h|h
  · rw [abs_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ ha.le h d)))]
    exact hle a b ha h (by linarith) (by nlinarith)
  · rw [abs_sub_comm,abs_of_nonneg (sub_nonneg.mpr
      (one_div_le_one_div_of_le (by positivity) (pow_le_pow_left₀ hb.le h d)))]
    exact (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb.le h 2)
      (sub_nonneg.mpr (one_div_le_one_div_of_le (by positivity)
        (pow_le_pow_left₀ hb.le h d)))).trans (hle b a hb h (by linarith) (by nlinarith))

theorem kernel_lip (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.boundary, ∀ z ∈ D.boundary, ∀ y ∈ D.boundary, x ≠ y → z ≠ y →
      2 * ‖x-z‖ ≤ ‖x-y‖ →
      ‖kernelSum D 0 x y - kernelSum D 0 z y‖ ≤ C * ‖x-z‖ * (1 / ‖x-y‖^(d-1)) := by
  obtain ⟨r,s⟩ := smooth_rolling D
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  have hr := s.pos
  have hp : 0 < d := by omega
  let L := numeratorFactor d r
  have hl : 0 ≤ L := by unfold L numeratorFactor;positivity
  refine ⟨L+C*(3*d*2^d),by positivity,?_⟩
  intro x hx z hz y hy h₁ h₂ ht
  have ha := norm_pos_iff.mpr (sub_ne_zero.mpr h₁)
  have hb := norm_pos_iff.mpr (sub_ne_zero.mpr h₂)
  have he := abs_norm_sub_norm_le (x-y) (z-y)
  rw [sub_sub_sub_cancel_right] at he
  have hg := inverse_gap ha hb (norm_nonneg _) he ht hp
  have hf := numerator_bound hd h₂ (hk z hz y hy h₂)
  let a := 1 / ‖x-y‖^d
  let b := 1 / ‖z-y‖^d
  have eq {B : Type} [NormedAddCommGroup B] [NormedSpace ℝ B] (u v : B) :
      a • u - b • v = a • (u-v) + (a-b) • v := by rw [smul_sub,sub_smul];abel
  rw [kernel_numerator,kernel_numerator,eq (numerator D x y) (numerator D z y)]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_of_nonneg (by unfold a;positivity : 0 ≤ a),Real.norm_eq_abs]
  have hu : a * ‖numerator D x y - numerator D z y‖ ≤ L * ‖x-z‖ * (1 / ‖x-y‖^(d-1)) := by
    refine (mul_le_mul_of_nonneg_left (numerator_lip s hx hz hy ht)
      (by unfold a;positivity : 0 ≤ a)).trans ?_
    unfold a L
    rw [show ‖x-y‖^d = ‖x-y‖^(d-1)*‖x-y‖ by rw [← pow_succ,Nat.sub_add_cancel hp]]
    field_simp
    exact le_rfl
  have hv := mul_le_mul_of_nonneg_left hf (abs_nonneg (a-b))
  have hw : |a-b| * ‖z-y‖^2 ≤ 3*d*2^d*‖x-z‖*(1/‖x-y‖^(d-1)) := hg
  linarith only [hu,hv,mul_le_mul_of_nonneg_left hw hC.le]

end KS
end Szego.Geometry
