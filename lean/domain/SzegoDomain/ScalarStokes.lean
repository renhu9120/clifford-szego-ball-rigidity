import SzegoDomain.VolumeKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def scalarForm (ψ : V → ℝ) (a x : V) : V →L[ℝ] Ops d :=
  ψ x • (((ContinuousLinearMap.mul ℝ (Ops d)).flip (cauchy (coords d) d a x)).comp (coords d))

lemma scalarForm_smooth {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) {a x : V} (hn : x ≠ a) :
    ContDiffAt ℝ 1 (scalarForm ψ a) x := by
  have he : scalarForm ψ a = greenForm (coords d) (fun y => ψ y • (1 : Ops d))
      (cauchy (coords d) d a) := by
    funext y
    apply ContinuousLinearMap.ext
    intro v
    change ψ y • (coords d v * cauchy (coords d) d a y) =
      (ψ y • (1 : Ops d)) * coords d v * cauchy (coords d) d a y
    rw [smul_mul_assoc,one_mul,smul_mul_assoc]
  rw [he]
  exact green_smooth _ ((hs.contDiffAt.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).smul
    (contDiffAt_const (c := (1 : Ops d)))) (cauchy_C1 hn _)

def testGradient (ψ : V → ℝ) (x : V) := coords d (gradient ψ x)

lemma testGradient_cont {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) : Continuous (testGradient ψ) :=
  (coords d).continuous.comp (Para.grad_cont (hs.of_le (by simp)))

lemma testGradient_compact {ψ : V → ℝ} (hs : HasCompactSupport ψ) :
    HasCompactSupport (testGradient ψ) :=
  ((hs.fderiv ℝ).comp_left (map_zero (toDual ℝ V).symm)).comp_left (map_zero (coords d))

lemma scalarForm_div (hd : 0 < d) {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) {a x : V} (hn : x ≠ a) :
    ballDiv (scalarForm ψ a) x = -(testGradient ψ x * cauchy (coords d) d x a) := by
  let K := cauchy (coords d) d a
  let X := coords d
  have hK := (cauchy_deriv hd hn X).1
  have hv (v : V) :
      fderiv ℝ (scalarForm ψ a) x v v =
        ⟪gradient ψ x,v⟫ • (X v * K x) + ψ x • (X v * pd v K x) := by
    have he := (ContinuousLinearMap.apply ℝ (Ops d) v).hasFDerivAt.comp x
      ((scalarForm_smooth hs hn).differentiableAt (by simp)).hasFDerivAt
    have eq : fderiv ℝ (scalarForm ψ a) x v v =
        pd v (fun y => ψ y • (X v * K y)) x := (DFunLike.congr_fun he.fderiv v).symm
    rw [eq,pd_smul (hs.differentiable (by simp) x) (hK.const_mul _) v]
    have h₁ : pd v ψ x = ⟪gradient ψ x,v⟫ := (toDual_symm_apply).symm
    have h₂ : pd v (fun y => X v * K y) x = X v * pd v K x :=
      DFunLike.congr_fun (hK.hasFDerivAt.const_mul (X v)).fderiv v
    rw [h₁,h₂]
  have h : (∑ i, X (axes d i) * pd (axes d i) K x) = 0 := cauchy_left (axes_frame d) hd hn
  change (∑ i, fderiv ℝ (scalarForm ψ a) x (EuclideanSpace.single i 1)
    (EuclideanSpace.single i 1)) = _
  simp_rw [← EuclideanSpace.basisFun_apply]
  change (∑ i, fderiv ℝ (scalarForm ψ a) x (axes d i) (axes d i)) = _
  simp_rw [hv]
  rw [Finset.sum_add_distrib,← Finset.smul_sum,h,smul_zero,add_zero]
  simp_rw [← smul_mul_assoc,← Finset.sum_mul,expand_frame (axes d) X]
  rw [cauchy_swap (coords d) x a]
  have hneg (u v : Ops d) : u * -v = -(u*v) := by ext f i; simp
  rw [hneg,neg_neg]
  rfl

lemma scalarForm_flux (hd : 0 < d) (ψ : V → ℝ) (a : V) {t : ℝ} (ht : 0 < t) :
    sphereFlux (fun y => scalarForm ψ a (a+y)) t =
      ∫ w : unitSphere d, ψ (a + t • (w : V)) • (1 : Ops d) ∂sphereMeasure d := by
  apply integral_congr_ae
  filter_upwards with w
  change t^(d-1) • (ψ (a+t • (w : V)) • (coords d w * cauchy (coords d) d a
    (a+t • (w : V)))) = _
  rw [smul_comm, (unit_cancel (axes_frame d) hd a ht w).2]

end Szego.Geometry
