import SzegoDomain.Concentration

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def offset (D : SmoothDomain d) (t : ℝ) (x : V) := x + t • D.normal x

def qdist (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  1 / ‖offset D t x - y‖ ^ d

def shiftVector (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  qdist D t x y • (offset D t x - y)

def shiftError (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  (qdist D t x y - qdist D t y x) • (x-y) +
    (t*qdist D t x y) • (D.normal x - D.normal y)

def shiftMass (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  t*qdist D t x y + t*qdist D t y x

lemma shift_decomposition (D : SmoothDomain d) (t : ℝ) (x y : V) :
    shiftVector D t x y + shiftVector D t y x =
    shiftMass D t x y • D.normal y + shiftError D t x y := by
  unfold shiftVector shiftError shiftMass offset
  module

lemma power_gap {x y L : ℝ} (hx : 0 < x) (hxy : x ≤ y)
    (he : y^2-x^2 ≤ L*y^2) (d : ℕ) :
    1/x^d - 1/y^d ≤ d*L*(1/x^d) := by
  have hy := hx.trans_le hxy
  have h1 := ratio_bound (div_nonneg hx.le hy.le) ((div_le_one hy).mpr hxy) d
  have h2 : 1-(x/y)^2 ≤ L := by
    rw [div_pow]
    field_simp
    linarith
  have h3 := h1.trans (mul_le_mul_of_nonneg_left h2 (Nat.cast_nonneg _))
  rw [div_pow] at h3
  field_simp at h3 ⊢
  linarith

variable {D : SmoothDomain d} {r t : ℝ} {x y : Space d}

lemma offset_bounds (s : Rolling D.inner D.normal r) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) :
    t ≤ ‖offset D t x-y‖ ∧ ‖x-y‖ ≤ 2*‖offset D t x-y‖ ∧
    ‖offset D t x-y‖ ≤ t+‖x-y‖ ∧
    |‖offset D t x-y‖^2 - (‖x-y‖^2 + t^2)| ≤ 2*t*(2*r)⁻¹*‖x-y‖^2 := by
  have hx' : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  obtain ⟨a,_,b,_,_⟩ := s.ray_comparison D.isOpen_inner hx' hy' ht hr
  refine ⟨a,b,?_,?_⟩
  · unfold offset
    rw [add_sub_right_comm,add_comm (x-y)]
    exact (norm_add_le _ _).trans (by rw [norm_smul,Real.norm_of_nonneg ht.le,s.unit _ hx',mul_one])
  · have h := s.chord D.isOpen_inner hx' hy'
    rw [← neg_sub x y,inner_neg_right,abs_neg,norm_neg] at h
    unfold offset
    rw [add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,real_inner_comm,
      norm_smul,Real.norm_of_nonneg ht.le,s.unit _ hx',mul_one]
    rw [show ‖x-y‖^2 + 2 * (t * ⟪D.normal x,x-y⟫) + t^2 - (‖x-y‖^2+t^2) =
        2*t*⟪D.normal x,x-y⟫ by ring,abs_mul,abs_of_pos (by positivity : 0 < 2*t),mul_assoc (2*t)]
    exact mul_le_mul_of_nonneg_left h (by positivity)

lemma shift_mass_bounds (s : Rolling D.inner D.normal r) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) :
    approxKernel t x y ≤ t*qdist D t x y ∧
    t*qdist D t x y ≤ 3^d * approxKernel t x y := by
  obtain ⟨a,b,c,_⟩ := offset_bounds s hx hy ht hr
  have hp := ht.trans_le a
  unfold qdist approxKernel
  rw [mul_one_div]
  constructor
  · exact div_le_div_of_nonneg_left ht.le (by positivity) (pow_le_pow_left₀ hp.le c _)
  · have he := pow_le_pow_left₀ (by positivity) (by linarith :
      t+‖x-y‖ ≤ 3 * ‖offset D t x-y‖) d
    rw [mul_pow] at he
    rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity)]
    nlinarith [mul_le_mul_of_nonneg_left he ht.le]

lemma offset_diff_le (s : Rolling D.inner D.normal r) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) :
    qdist D t x y - qdist D t y x ≤ (d * (16 * (2*r)⁻¹) * 3^d) * approxKernel t x y := by
  obtain ⟨a,b,_,h⟩ := offset_bounds s hx hy ht hr
  obtain ⟨a',b',_,h'⟩ := offset_bounds s hy hx ht hr
  have hp := ht.trans_le a
  have hq := ht.trans_le a'
  have hR := s.pos
  rw [norm_sub_rev y x] at h' b'
  rcases le_total ‖offset D t x-y‖ ‖offset D t y-x‖ with l|l
  · have hgap : ‖offset D t y-x‖^2 - ‖offset D t x-y‖^2 ≤
        (16 * (2*r)⁻¹*t) * ‖offset D t y-x‖^2 := by
      have h1 := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) b' 2)
        (by positivity : 0 ≤ 4*t*(2*r)⁻¹)
      linarith [(abs_le.mp h).1,(abs_le.mp h').2]
    refine (power_gap hp l hgap d).trans ?_
    have he := mul_le_mul_of_nonneg_left (shift_mass_bounds s hx hy ht hr).2
      (by positivity : 0 ≤ (d : ℝ) * (16 * (2*r)⁻¹))
    unfold qdist at he
    linarith
  · refine le_trans (sub_nonpos.mpr (one_div_le_one_div_of_le (by positivity)
      (pow_le_pow_left₀ hq.le l d))) ?_
    exact mul_nonneg (by positivity) (approx_nn ht x y)

end Szego.Geometry
