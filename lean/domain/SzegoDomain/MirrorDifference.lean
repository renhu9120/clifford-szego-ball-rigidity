import SzegoDomain.ReflectionGeometry

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}
variable {p y : Space d} {r t : ℝ}

lemma mirror_identity (hd : 0 < d) (D : SmoothDomain d) (s : Rolling D.inner D.normal r) (h : Near D a p)
    (y : V) :
    let z := offset D ‖a-p‖ p
    let X := coords d
    let N := normalMatrix D
    sphereArea d • (cauchyDatum D a y - mirror D p ‖a-p‖ y) =
      (1/‖y-a‖^d) • ((N y-N p)*X (y-a) + (2*⟪D.normal p,y-p⟫) • (1:Ops d)) +
      (1/‖y-z‖^d - 1/‖y-a‖^d) • (X (y-z)*N p) := by
  intro z X N
  have ht : y-a = y-p+‖a-p‖ • D.normal p := by
    rw [show ‖a-p‖ • D.normal p = -(a-p) from (neg_eq_iff_eq_neg.mpr (near_direction s h)).symm]
    abel
  have he : N p * X (y-a) + X (y-z) * N p = (2*⟪D.normal p,y-p⟫) • (1:Ops d) := by
    rw [ht,show y-z = (y-p)-‖a-p‖ • D.normal p by unfold z offset;abel,map_add,map_sub X (y-p),
      map_smul,mul_add,sub_mul,mul_smul_comm,smul_mul_assoc]
    unfold X N normalMatrix
    rw [← cliff_anti (axes_frame d)]
    abel
  have hp := (sphereArea_pos hd).ne'
  have hsub (a b : ℝ) (w : Ops d) : (a-b) • w = a • w - b • w := by ext u i;simp [sub_mul]
  have hneg (a : ℝ) (w : Ops d) : (-a) • w = -(a • w) := by ext u i;simp
  rw [← he,sub_mul,hsub]
  unfold cauchyDatum normalWeight mirror cauchy
  simp only [smul_sub,smul_mul_assoc,mul_smul_comm,hneg,smul_inv_smul₀ hp,
    one_div,smul_add,sub_neg_eq_add]
  rw [smul_comm (sphereArea d) ((‖y-a‖^d)⁻¹),smul_inv_smul₀ hp]
  unfold X N z normalMatrix
  abel

def mirrorFactor (d : ℕ) (r : ℝ) :=
  3^d * (‖coords d‖^2*r⁻¹ + 2*(2*r)⁻¹*‖(1:Ops d)‖) +
    (2*d)* (2*(2*r)⁻¹) * 3^d * ‖coords d‖^2

lemma mirror_numer (s : Rolling D.inner D.normal r) (h : Near D a p)
    (hy : y ∈ D.boundary) :
    ‖(normalMatrix D y-normalMatrix D p)*coords d (y-a) +
      (2*⟪D.normal p,y-p⟫) • (1:Ops d)‖ ≤
    (‖coords d‖^2*r⁻¹ + 2*(2*r)⁻¹*‖(1:Ops d)‖) * (‖a-p‖+‖p-y‖)^2 := by
  have hp : p ∈ frontier D.inner := by rw [D.frontier_inner];exact h.2.1
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hR := s.pos
  have h1 := s.normal_lip hy' hp
  have h2 := s.chord D.isOpen_inner hp hy'
  rw [norm_sub_rev y p] at h1 h2
  let b := ‖a-p‖+‖p-y‖
  have hh : ‖p-y‖ ≤ b := le_add_of_nonneg_left (norm_nonneg _)
  have hx := (near_geometry h hy).2.2
  refine (norm_add_le _ _).trans ?_
  rw [add_mul (‖coords d‖^2*r⁻¹)]
  apply add_le_add
  · rw [normalMatrix,normalMatrix,← map_sub]
    refine (norm_mul_le _ _).trans (((mul_le_mul ((coords d).le_opNorm _) ((coords d).le_opNorm _)
      (norm_nonneg _) (by positivity))).trans ?_)
    refine (mul_le_mul (mul_le_mul_of_nonneg_left (h1.trans
      (mul_le_mul_of_nonneg_left hh (by positivity))) (norm_nonneg (coords d)))
      (mul_le_mul_of_nonneg_left hx (norm_nonneg (coords d))) (by positivity)
      (by unfold b;positivity)).trans_eq ?_
    unfold b
    ring
  · rw [norm_smul,Real.norm_eq_abs,abs_mul,abs_of_pos (by norm_num : (0:ℝ)<2)]
    refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
      (h2.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hh 2)
      (by positivity))) (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg _)).trans_eq ?_
    unfold b
    ring

end Szego.Geometry.Pole
