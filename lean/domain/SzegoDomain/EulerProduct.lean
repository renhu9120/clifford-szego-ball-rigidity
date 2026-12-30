import SzegoDomain.EulerRigidity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Euler

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}


variable {A : Type} [NormedRing A] [NormedAlgebra ℝ A]
variable {E : Type} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
variable {F G : E → A} {x a : E} {X : E →L[ℝ] A} {b : OrthonormalBasis (Fin d) ℝ E}

lemma anti_derivative (h : Szego.Frame b X) (F : E → A) (x v : E) :
    (∑ i, X (b i) * (X v * pd (b i) F x)) + X v * leftD b (X ∘ b) F x =
      (2:ℝ) • pd v F x := by
  have he := congrArg (fderiv ℝ F x) (b.sum_repr v)
  simp only [map_sum,map_smul,OrthonormalBasis.repr_apply_apply] at he
  unfold leftD
  rw [Finset.mul_sum,← Finset.sum_add_distrib]
  simp only [Function.comp_apply,← mul_assoc,← add_mul,cliff_anti h,smul_mul_assoc,one_mul,
    mul_smul,pd,← Finset.smul_sum,he]

lemma radial_dirac (h : Szego.Frame b X) (hf : DifferentiableAt ℝ F x)
    (hm : leftD b (X ∘ b) F x = 0) (a : E) :
    leftD b (X ∘ b) (fun y => X (y-a) * F y) x = (d:ℝ) • F x + (2:ℝ) • pd (x-a) F x := by
  have hx : HasFDerivAt (fun y => X (y-a)) X x :=
    X.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have he (i : Fin d) :
      X (b i) * pd (b i) (fun y => X (y-a) * F y) x =
        F x + X (b i) * (X (x-a) * pd (b i) F x) := by
    rw [pd_mul hx.differentiableAt hf,
      show pd (b i) (fun y => X (y-a)) x = X (b i) from DFunLike.congr_fun hx.fderiv _,
      mul_add,← mul_assoc,h.sq,one_mul]
  have hh := anti_derivative h F x (x-a)
  rw [hm,mul_zero,add_zero] at hh
  simp only [leftD,Function.comp_apply,he,Finset.sum_add_distrib,hh,Finset.sum_const,
    Finset.card_univ,Fintype.card_fin,← Nat.cast_smul_eq_nsmul ℝ]

lemma left_conjugate (h : Szego.Frame b X) (hg : DifferentiableAt ℝ G x)
    (j : Fin d) (he : leftD b (X ∘ b) (fun y => X (b j) * G y) x = 0) :
    leftD b (X ∘ b) G x = (2:ℝ) • (X (b j) * pd (b j) G x) := by
  have h1 (v : E) : pd v (fun y => X (b j) * G y) x = X (b j) * pd v G x :=
    DFunLike.congr_fun (hg.hasFDerivAt.const_mul _).fderiv v
  simp only [leftD,Function.comp_apply,h1] at he
  have hh := anti_derivative h G x (b j)
  rw [he,zero_add] at hh
  have hi := congrArg (X (b j) * ·) hh
  rwa [← mul_assoc,h.sq,one_mul,mul_smul_comm] at hi

lemma euler_at (h : Szego.Frame b X) (hf : DifferentiableAt ℝ F x)
    (hm : leftD b (X ∘ b) F x = 0) (j : Fin d)
    (he : leftD b (X ∘ b) (fun y => X (b j) * (X (y-a) * F y)) x = 0) :
    (((d:ℝ)-2)/2) • F x + fderiv ℝ F x (x-a) =
      X (b j) * X (x-a) * pd (b j) F x + 0 := by
  have hx : HasFDerivAt (fun y => X (y-a)) X x :=
    X.hasFDerivAt.comp x ((hasFDerivAt_id x).sub_const a)
  have h0 := left_conjugate h (G := fun y => X (y-a) * F y)
    (hx.differentiableAt.mul hf) j he
  rw [radial_dirac h hf hm,pd_mul hx.differentiableAt hf,
    show pd (b j) (fun y => X (y-a)) x = X (b j) from DFunLike.congr_fun hx.fderiv _,
    mul_add,← mul_assoc,h.sq,one_mul,← mul_assoc,smul_add] at h0
  apply (smul_right_inj (M := A) (by norm_num : (2:ℝ) ≠ 0)).mp
  rw [add_zero,smul_add,smul_smul,mul_div_cancel₀ _ (by norm_num : (2:ℝ) ≠ 0),sub_smul]
  unfold pd at h0 ⊢
  rw [sub_add_eq_add_sub,h0,add_sub_cancel_left]

end Szego.Geometry.Euler
