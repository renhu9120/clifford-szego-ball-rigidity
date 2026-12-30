import SzegoDomain.UniformInterior

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

lemma Round.interior_radius (h : Round D e) (j : Fin d) (ha : (0:V) ∈ D.inner)
    (hx : x ∈ closure D.inner) : ‖x‖ ≤ 2 := by
  obtain ⟨p,hp,_,hm⟩ := farthest D.isOpen_inner D.isCompact_closure_inner ha (axes d j)
    ((axes d).orthonormal.1 j)
  rw [D.frontier_inner] at hp
  have hh := hm x hx
  rw [sub_zero,sub_zero] at hh
  linarith [(abs_le.mp (h.radius hp)).2,h.small]

def poleScale (j : Fin d) (x : V) := ‖x‖^(d-2) • paravector j x
def scaleCost (j : Fin d) := (2:ℝ)^(d-2) * (‖gamma j‖ * (‖coords d‖ * 2))

lemma scale_bound (j : Fin d) (hx : ‖x‖ ≤ 2) : ‖poleScale j x‖ ≤ scaleCost j := by
  rw [poleScale,paravector,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine mul_le_mul (pow_le_pow_left₀ (norm_nonneg _) hx _) ((norm_mul_le _ _).trans
    (mul_le_mul_of_nonneg_left (((coords d).le_opNorm _).trans
      (mul_le_mul_of_nonneg_left hx (norm_nonneg _))) (norm_nonneg _)))
      (norm_nonneg _) (by positivity)

lemma scale_fundamental (hd : 2 ≤ d) (j : Fin d) (hx : x ≠ 0) :
    poleScale j x * (sphereArea d • fundamental d j 0 x) = 1 := by
  have hp := norm_pos_iff.mpr hx
  rw [fundamental,smul_inv_smul₀ (sphereArea_pos (by omega : 0 < d)).ne',cauchy,sub_zero,
    poleScale,paravector,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,mul_assoc,
    ← mul_assoc (coords d x),cliff_sq (axes_frame d),smul_mul_assoc,one_mul,
    mul_smul_comm,gamma_sq,smul_smul,smul_smul]
  have he : ‖x‖^(d-2)*(‖x‖^d)⁻¹*‖x‖^2 = 1 := by
    rw [mul_right_comm,← pow_add,Nat.sub_add_cancel hd,mul_inv_cancel₀ (by positivity)]
  rw [he,one_smul]

lemma cancel_left {A B : Ops d} (h : IsUnit (A*B)) : IsUnit B := by
  obtain ⟨R,hR⟩ := h.exists_left_inv
  have he : R*A*B = 1 := by rw [mul_assoc,hR]
  exact (inverse_pair (reverse_inverse he)).1

lemma scaled_unit {H : Ops d} {t : ℝ} (h : IsUnit (t • H)) : IsUnit H :=
  cancel_left (A := t • (1:Ops d)) (by rw [smul_mul_assoc,one_mul];exact h)

lemma pole_unit (hd : 2 ≤ d) (j : Fin d) (ha : (0:V) ∈ D.inner) (hx : x ≠ 0)
    (ht : ‖poleScale j x * (sphereArea d • rightField D j (regularRightTrace D j ha) x)‖ < 1) :
    IsUnit (garabedian D j ha x) := by
  apply scaled_unit (t := sphereArea d)
  apply cancel_left (A := poleScale j x)
  rw [garabedian,smul_sub,mul_sub,scale_fundamental hd j hx]
  exact isUnit_one_sub_of_norm_lt_one ht


end Szego.Geometry.Perturb
