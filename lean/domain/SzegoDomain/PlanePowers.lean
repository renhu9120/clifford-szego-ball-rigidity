import SzegoDomain.WeightIdentity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def planeUnit (u v : V) := coords d u * coords d v

def plane (u v : V) : V →L[ℝ] Ops d :=
  (innerSL ℝ u).smulRight 1 + (‖v‖^2)⁻¹ • (innerSL ℝ v).smulRight (planeUnit u v)

lemma plane_value (u v x : V) :
    plane u v x = ⟪u,x⟫ • (1 : Ops d) + (‖v‖^2)⁻¹ • (⟪v,x⟫ • planeUnit u v) := rfl

lemma commutes_plane {u v : V} {Z : Ops d} (h : Commute Z (planeUnit u v)) (x : V) :
    Commute Z (plane u v x) :=
  ((Commute.one_right Z).smul_right (⟪u,x⟫ : ℝ)).add_right
    ((h.smul_right (⟪v,x⟫ : ℝ)).smul_right ((‖v‖^2)⁻¹ : ℝ))

lemma plane_even (u v x : V) : plane u v x ∈ evenAlg d :=
  (evenAlg d).add_mem ((evenAlg d).smul_mem (evenAlg d).one_mem _)
    ((evenAlg d).smul_mem ((evenAlg d).smul_mem (even_product u v) _) _)

lemma perp_anti {u v : V} (hp : ⟪u,v⟫ = 0) :
    coords d v * coords d u = -(coords d u * coords d v) := by
  apply eq_neg_of_add_eq_zero_left
  simpa only [real_inner_comm u v,hp,mul_zero,zero_smul] using
    cliff_anti (axes_frame d) v u

lemma plane_transpose {u v : V} (hp : ⟪u,v⟫ = 0) :
    Model.trans d (planeUnit u v) = -planeUnit u v := by
  rw [planeUnit,transpose_mul,transpose_coord,transpose_coord]
  exact perp_anti hp

lemma plane_square {u v : V} (hp : ⟪u,v⟫ = 0) :
    planeUnit u v * planeUnit u v = (-(‖u‖^2 * ‖v‖^2)) • (1 : Ops d) := by
  unfold planeUnit
  rw [← mul_assoc,mul_assoc _ (coords d v),perp_anti hp]
  have h1 {B : Type} [Ring B] (a b : B) : a * -(a*b) * b = -(a*a*(b*b)) := by
    simp only [mul_neg,neg_mul,mul_assoc]
  rw [h1 (coords d u) (coords d v),cliff_sq (axes_frame d),cliff_sq (axes_frame d),
    smul_mul_assoc,one_mul,smul_smul]
  exact (neg_smul _ _).symm

lemma plane_left {u v : V} (hp : ⟪u,v⟫ = 0) (hv : v ≠ 0) (x : V) :
    leftD (axes d) (coords d ∘ axes d) (plane u v) x = 0 := by
  have step (w : V) : coords d w * pd w (plane u v) x =
      ⟪u,w⟫ • coords d w +
      (‖v‖^2)⁻¹ • ((⟪v,w⟫ • coords d w) * planeUnit u v) := by
    rw [pd,(plane u v).hasFDerivAt.fderiv,plane_value,mul_add,
      mul_smul_comm,mul_one,mul_smul_comm,mul_smul_comm,smul_mul_assoc]
  unfold leftD
  simp only [Function.comp_apply,step,Finset.sum_add_distrib,← Finset.smul_sum,
    ← Finset.sum_mul,expand_frame (axes d) (coords d)]
  have he {B : Type} [Ring B] {a b : B} (hab : b*a = -(a*b)) :
      b*(a*b) = -(a*(b*b)) := by rw [← mul_assoc,hab,neg_mul,mul_assoc]
  rw [planeUnit,he (a := coords d u) (b := coords d v) (perp_anti hp),cliff_sq (axes_frame d),mul_smul_comm,mul_one,smul_neg,
    smul_smul,inv_mul_cancel₀ (pow_ne_zero _ (norm_ne_zero_iff.mpr hv)),one_smul,add_neg_cancel]

theorem plane_test (D : SmoothDomain d) {u v : V} (hp : ⟪u,v⟫ = 0)
    (hv : v ≠ 0) (m : ℕ) : MonoTest D (fun y => plane u v y ^ m) := by
  let f := plane u v
  have hs (k : ℕ) (x : V) : ContDiffAt ℝ 1 (fun y => f y ^ k) x := f.contDiff.contDiffAt.pow _
  refine ⟨fun x _ => hs m x,?_⟩
  intro x _
  induction m with
  | zero => simp [leftD,pd]
  | succ m ih =>
    let g := fun y => f y ^ m
    have hg := (hs m x).differentiableAt (by simp)
    have h (w) : Commute (g x) (pd w f x) := by
      rw [pd,f.hasFDerivAt.fderiv]
      exact (commutes_plane ((commutes_plane (Commute.refl (planeUnit u v)) x).symm) w).pow_left _
    have he (w : V) : coords d w * pd w (fun y => g y * f y) x =
        coords d w * pd w g x * f x + coords d w * pd w f x * g x := by
      rw [pd_mul hg f.differentiableAt,(h w).eq,mul_add,mul_assoc,mul_assoc]
    simp_rw [pow_succ]
    change leftD (axes d) (coords d ∘ axes d) (fun y => g y * f y) x = 0
    simp only [leftD,Function.comp_apply,he,Finset.sum_add_distrib,← Finset.sum_mul]
    have h1 : leftD (axes d) (coords d ∘ axes d) g x = 0 := ih
    have h2 : leftD (axes d) (coords d ∘ axes d) f x = 0 := plane_left hp hv x
    simp only [leftD,Function.comp_apply] at h1 h2
    rw [h1,h2,zero_mul,zero_mul,add_zero]

end Para
end Szego.Geometry
