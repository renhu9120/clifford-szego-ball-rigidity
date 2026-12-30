import SzegoDomain.DetHarnack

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

def growthOrder (d : ℕ) : ℕ := detOrder d * 2^d

theorem interior_floor (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x p, Near D x p → ‖x-p‖ ≤ R →
      ‖x-p‖^growthOrder (n+1) ≤ C * |(szegoKernel D ha x).det| := by
  obtain ⟨r,B,hr,hB,hwall⟩ := determinant_floor D hn hi
  obtain ⟨s,A,hs,hA,hseg⟩ := interior_sample D (closed_det D (by omega) ha) (detOrder (n+1)) hB
  obtain ⟨C,hC,hcmp⟩ := det_comparison D hn hi
  let K : ℕ := 2^(n+1)
  refine ⟨min r s,A^K*C,lt_min hr hs,by positivity,?_⟩
  intro x p hx hδ
  obtain ⟨y,hy,ht,he⟩ := hwall p hx.2.1 _ hx.pos (le_min_iff.mp hδ).1
  have hxy : ‖x-y‖ ≤ 2*‖x-p‖ := by
    rw [mem_ball,dist_eq_norm,norm_sub_rev] at ht
    linarith [norm_sub_le_norm_sub_add_norm_sub x p y]
  obtain ⟨z,hz,hl⟩ := hseg _ _ _ hx (le_min_iff.mp hδ).2 hy hxy he
  have hp := pow_le_pow_left₀ (by positivity) hl K
  rw [mul_pow] at hp
  rw [growthOrder,pow_mul,mul_assoc]
  exact hp.trans (mul_le_mul_of_nonneg_left (hcmp x p z hx hz) (by positivity))

def toSquare (d : ℕ) : Ops d ≃L[ℝ] Matrix (Blade d) (Blade d) ℝ :=
  (LinearMap.toContinuousLinearMap.symm.trans
    (LinearMap.toMatrixAlgEquiv (Pi.basisFun ℝ (Blade d))).toLinearEquiv).toContinuousLinearEquiv

def adjugateOp (d : ℕ) (f : Ops d) : Ops d :=
  (toSquare d).symm ((toSquare d f).adjugate)

lemma adjugate_cont (d : ℕ) : Continuous (adjugateOp d) :=
  (toSquare d).symm.continuous.comp (toSquare d).continuous.matrix_adjugate

lemma adjugate_identity (f g : Ops d) (he : f*g = 1) :
    adjugateOp d f = f.det • g := by
  let b := Pi.basisFun ℝ (Blade d)
  have hfg : toSquare d f * toSquare d g = 1 := by
    have h : f.toLinearMap * g.toLinearMap = 1 := congrArg ContinuousLinearMap.toLinearMap he
    exact (map_mul (LinearMap.toMatrixAlgEquiv b) f.toLinearMap g.toLinearMap).symm.trans
      ((congrArg (LinearMap.toMatrixAlgEquiv b) h).trans (map_one _))
  have hd : (toSquare d f).det = f.det := LinearMap.det_toMatrix b f.toLinearMap
  apply (toSquare d).injective
  rw [adjugateOp,ContinuousLinearEquiv.apply_symm_apply,map_smul,← hd]
  exact calc
    _ = (toSquare d f).adjugate * (toSquare d f * toSquare d g) := by rw [hfg,mul_one]
    _ = _ := by rw [← mul_assoc,Matrix.adjugate_mul,smul_mul_assoc,one_mul]

theorem inverse_polynomial (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    ∃ R C : ℝ, 0 < R ∧ 0 < C ∧ ∀ x p, Near D x p → ‖x-p‖ ≤ R →
      ‖x-p‖^growthOrder (n+1) * ‖Ring.inverse (szegoKernel D ha x)‖ ≤ C := by
  obtain ⟨R,A,hR,hA,hfloor⟩ := interior_floor D hn hi
  obtain ⟨B,hb⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    ((adjugate_cont (n+1)).comp_continuousOn (closed_continuous D (by omega) ha))
  refine ⟨R,A*(|B|+1),hR,by positivity,?_⟩
  intro x p hx hr
  have he := hb x (subset_closure hx.1)
  rw [Function.comp_apply,closed_inner D ha hx.1,
    adjugate_identity _ _ (Ring.mul_inverse_cancel _ (szego_units D hi hx.1)),
    norm_smul,Real.norm_eq_abs] at he
  refine (mul_le_mul_of_nonneg_right (hfloor _ _ hx hr) (norm_nonneg _)).trans ?_
  rw [mul_assoc]
  exact mul_le_mul_of_nonneg_left (he.trans ((le_abs_self _).trans (lt_add_one _).le)) hA.le

end Para
end Szego.Geometry
