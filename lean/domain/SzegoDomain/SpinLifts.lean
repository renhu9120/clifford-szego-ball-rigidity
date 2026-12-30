import SzegoDomain.ConformalDomain

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

structure Weights (C : Chart D P) where
  A : Space (n+1) → Cl n
  B : Space (n+1) → Cl n
  regA : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 A x
  regB : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 B x
  monoA : ∀ x ∈ D.inner, equation .right A x
  monoB : ∀ x ∈ D.inner, equation .left B x
  normA : ∀ x ∈ closure D.inner, barMap n (A x) * A x = (C.scale x)^n • (1:Cl n)
  normB : ∀ x ∈ closure D.inner, B x * barMap n (B x) = (C.scale x)^n • (1:Cl n)
  spin : ∀ x ∈ closure D.inner, ∀ v, A x * regPara n v * B x =
    (C.scale x)^n • regPara n (C.orth x v)

variable {C : Chart D P}

lemma Chart.jac (C : Chart D P) (hx : x ∈ closure D.inner) :
    |(fderiv ℝ C.T x).det| = C.scale x ^ (n+1) := by
  rw [(C.diff x hx).fderiv]
  change |LinearMap.det (C.scale x • (C.orth x).toLinearEquiv.toLinearMap)| = _
  rw [LinearMap.det_smul,abs_mul,orth_det,mul_one,abs_of_pos (pow_pos (C.pos _ hx) _),
    finrank_euclideanSpace_fin]

lemma Chart.onClosed (C : Chart D P) (hx : x ∈ closure D.inner) : C.T x ∈ closure P.inner := by
  by_cases h : x ∈ D.inner
  · exact subset_closure (C.bij.mapsTo h)
  exact wall_closure P (C.wall (by rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hx,h⟩))

lemma weight_switch {u v : Cl n} {t : ℝ} (ht : t ≠ 0) (hu : u*v = t • (1:Cl n)) :
    v*u = t • (1:Cl n) := by
  have h1 : u * (t⁻¹ • v) = 1 := by rw [mul_smul_comm,hu,inv_smul_smul₀ ht]
  have he := reverse_inverse h1
  rw [smul_mul_assoc] at he
  rw [← he,smul_inv_smul₀ ht]

lemma Weights.left_axis (q : Weights C) (hx : x ∈ closure D.inner) (v : W) :
    regPara n ((C.orth x).symm v) * q.B x = barMap n (q.A x) * regPara n v := by
  have ht := (pow_pos (C.pos x hx) n).ne'
  have h := congrArg (barMap n (q.A x) * ·) (q.spin x hx ((C.orth x).symm v))
  rw [LinearIsometryEquiv.apply_symm_apply,← mul_assoc,← mul_assoc,q.normA x hx,
    smul_mul_assoc,one_mul,smul_mul_assoc,mul_smul_comm] at h
  exact (smul_right_inj (M := Cl n) ht).mp h

lemma Weights.right_axis (q : Weights C) (hx : x ∈ closure D.inner) (v : W) :
    q.A x * regPara n ((C.orth x).symm v) = regPara n v * barMap n (q.B x) := by
  have ht := (pow_pos (C.pos x hx) n).ne'
  have h := congrArg (· * barMap n (q.B x)) (q.spin x hx ((C.orth x).symm v))
  rw [LinearIsometryEquiv.apply_symm_apply,mul_assoc _ (q.B x),q.normB x hx,
    mul_smul_comm,mul_one,smul_mul_assoc] at h
  exact (smul_right_inj (M := Cl n) ht).mp h

lemma para_axis (i : Fin (n+1)) : regPara n (axes (n+1) i) = gen n i := regPara_eq _

lemma axis_sum (R : W ≃ₗᵢ[ℝ] W) (v : W) :
    ∑ i, ⟪v,R (axes (n+1) i)⟫ • gen n i = regPara n (R.symm v) := by
  simp_rw [real_inner_comm _ v,LinearIsometryEquiv.inner_map_eq_flip,← para_axis]
  simpa only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] using
    congrArg (regPara n) ((axes (n+1)).sum_repr (R.symm v))

end Covariance
end Para
end Szego.Geometry
