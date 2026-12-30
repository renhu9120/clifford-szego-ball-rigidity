import SzegoDomain.CurrentMain

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def weakPart (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  coords d (shiftVector D t x y) * (normalMatrix D y - normalMatrix D x) +
    (2 * (qdist D t x y * ⟪D.normal x,x-y⟫)) • (1 : Ops d)

def kernelSum (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  coords d (shiftVector D t x y) * normalMatrix D y +
    normalMatrix D x * coords d (shiftVector D t x y)

lemma split (D : SmoothDomain d) (t : ℝ) {x : V} (hx : x ∈ D.boundary) (y : V) :
    kernelSum D t x y = weakPart D t x y + (2*(t*qdist D t x y)) • (1 : Ops d) := by
  have h : ⟪D.normal x,shiftVector D t x y⟫ = qdist D t x y * (⟪D.normal x,x-y⟫ + t) := by
    rw [shiftVector,offset,add_sub_right_comm,inner_smul_right,inner_add_right,
      real_inner_smul_right,real_inner_self_eq_norm_sq,D.norm_normal_of_mem_boundary hx,
      one_pow,mul_one]
  have he := cliff_anti (axes_frame d) (D.normal x) (shiftVector D t x y)
  rw [h,mul_add,mul_add,mul_comm (qdist D t x y) t,add_smul] at he
  unfold kernelSum weakPart normalMatrix
  rw [mul_sub,add_assoc (_ - _),← he]
  abel

def remFlux (D : SmoothDomain d) (t : ℝ) (x y : V) :=
  qdist D t x y * (⟪D.normal y,x-y⟫ + t * ⟪D.normal y,D.normal x-D.normal y⟫)

lemma flux_split (D : SmoothDomain d) (t : ℝ) (x : V) {y : V} (hy : y ∈ D.boundary) :
    flux D.normal (offset D t x) y d = remFlux D t x y + t*qdist D t x y := by
  rw [flux,remFlux,inner_sub_right _ (D.normal x) (D.normal y),real_inner_self_eq_norm_sq,D.norm_normal_of_mem_boundary hy]
  unfold qdist
  have e : offset D t x - y = x-y + t • D.normal x := add_sub_right_comm _ _ _
  rw [e,inner_add_right,real_inner_smul_right]
  ring

variable {D : SmoothDomain d} {r t : ℝ} {x y : Space d}

lemma qnn (D : SmoothDomain d) (t : ℝ) (x y : V) : 0 ≤ qdist D t x y := by
  unfold qdist;positivity

lemma qbound (s : Rolling D.inner D.normal r) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) :
    qdist D t x y ≤ 3^d/(t+‖x-y‖)^d := by
  have he := (shift_mass_bounds s hx hy ht hr).2
  rw [approxKernel,← mul_div_assoc,mul_comm ((3:ℝ)^d),mul_div_assoc] at he
  exact le_of_mul_le_mul_left he ht

lemma scale_bound (hd : 2 ≤ d) (ht : 0 < t) (hne : x ≠ y) :
    1/(t+‖x-y‖)^d * (t+‖x-y‖)^2 ≤ newton x y d := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
  unfold newton
  rw [show (t+‖x-y‖)^d = (t+‖x-y‖)^(d-2)*(t+‖x-y‖)^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
  field_simp
  gcongr
  linarith

lemma q_weak (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) (hne : x ≠ y) :
    qdist D t x y * (t+‖x-y‖)^2 ≤ 3^d * newton x y d := by
  have he := mul_le_mul_of_nonneg_right (qbound s hx hy ht hr) (sq_nonneg (t+‖x-y‖))
  have hi := mul_le_mul_of_nonneg_left (scale_bound hd ht hne) (by positivity : 0 ≤ (3:ℝ)^d)
  rw [← mul_assoc,mul_one_div] at hi
  exact he.trans hi

lemma tame_remFlux (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) (hne : x ≠ y) :
    ‖remFlux D t x y‖ ≤ (3^d*((2*r)⁻¹+r⁻¹)) * newton x y d := by
  have hR := s.pos
  have hx' : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hn := s.normal_lip hx' hy'
  have ha := abs_real_inner_le_norm (D.normal y) (D.normal x - D.normal y)
  rw [s.unit _ hy',one_mul] at ha
  rw [remFlux,Real.norm_eq_abs,abs_mul,abs_of_nonneg (qnn _ _ _ _)]
  refine (mul_le_mul_of_nonneg_left (abs_add_le _ _) (qnn _ _ _ _)).trans ?_
  rw [abs_mul,abs_of_pos ht]
  have hc := s.chord D.isOpen_inner hy' hx'
  have e : (2*r)⁻¹*‖x-y‖^2 + t * (r⁻¹ * ‖x-y‖) ≤
      ((2*r)⁻¹+r⁻¹) * (t+‖x-y‖)^2 := by
    rw [add_mul,mul_left_comm t]
    gcongr <;> nlinarith [norm_nonneg (x-y)]
  have hi := (add_le_add hc (mul_le_mul_of_nonneg_left (ha.trans hn) ht.le)).trans e
  refine (mul_le_mul_of_nonneg_left hi (qnn _ _ _ _)).trans ?_
  have hq := mul_le_mul_of_nonneg_left (q_weak s hd hx hy ht hr hne)
    (by positivity : 0 ≤ (2*r)⁻¹+r⁻¹)
  linarith


def kernelBound (d : ℕ) (r : ℝ) :=
  (‖coords d‖^2*r⁻¹ + (2*(2*r)⁻¹)*‖(1 : Ops d)‖)*3^d

theorem tame_weakPart (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) (hne : x ≠ y) :
    ‖weakPart D t x y‖ ≤ kernelBound d r * newton x y d := by
  have hR := s.pos
  have hx' : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  let R := t + ‖x-y‖
  have hp : 0 < R := by unfold R;positivity
  have hu : ‖x-y‖ ≤ R := le_add_of_nonneg_left ht.le
  have hq := qnn D t x y
  have h1 : ‖coords d (shiftVector D t x y)‖ ≤ ‖coords d‖ * (qdist D t x y * R) := by
    refine ((coords d).le_opNorm _).trans (mul_le_mul_of_nonneg_left ?_ (norm_nonneg _))
    rw [shiftVector,norm_smul,Real.norm_of_nonneg hq]
    exact mul_le_mul_of_nonneg_left (offset_bounds s hx hy ht hr).2.2.1 hq
  have h2 : ‖normalMatrix D y - normalMatrix D x‖ ≤ ‖coords d‖ * (r⁻¹ * R) := by
    rw [norm_sub_rev,normalMatrix,normalMatrix,← map_sub]
    exact ((coords d).le_opNorm _).trans (mul_le_mul_of_nonneg_left
      ((s.normal_lip hx' hy').trans (mul_le_mul_of_nonneg_left hu (by positivity))) (norm_nonneg _))
  have h3 := s.chord D.isOpen_inner hx' hy'
  rw [← neg_sub x y,inner_neg_right,abs_neg,norm_neg] at h3
  have h4 := h3.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hu 2)
    (by positivity))
  unfold weakPart
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2),abs_mul,
    abs_of_nonneg hq]
  have he := (norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (by positivity))
  have hb := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (mul_le_mul_of_nonneg_left h4 hq) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg (1 : Ops d))
  refine (add_le_add he hb).trans ?_
  have h5 : qdist D t x y * R^2 ≤ 3^d * newton x y d := q_weak s hd hx hy ht hr hne
  have h6 := mul_le_mul_of_nonneg_left h5
    (by positivity : 0 ≤ ‖coords d‖^2*r⁻¹ + (2*(2*r)⁻¹)*‖(1 : Ops d)‖)
  unfold kernelBound
  linarith

end KS
end Szego.Geometry
