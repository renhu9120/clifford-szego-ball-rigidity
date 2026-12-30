import SzegoDomain.PlanarFixed

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Direct
open Szego.Model KS Pole Covariance
variable {n : ℕ} {D : SmoothDomain (n+1)} {x a : Space (n+1)} {ha : a ∈ D.inner}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

section
variable {E F G : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedAddCommGroup F] [NormedSpace ℝ F] [NormedAddCommGroup G] [NormedSpace ℝ G]

def hess (H : E → G) := fderiv ℝ (fderiv ℝ H)

lemma affine_second {g : E → F} {L : E →L[ℝ] F} {H : F → G} {u : E}
    (hg : ∀ y, HasFDerivAt g L y) (hH : ContDiffAt ℝ 2 H (g u)) (c : ℝ) (v w : E) :
    hess (fun y => c • H (g y)) u v w = c • hess H (g u) (L v) (L w) := by
  let M := c • ((ContinuousLinearMap.compL ℝ E F G).flip L)
  have he : fderiv ℝ (fun y => c • H (g y)) =ᶠ[𝓝 u] M ∘ (fderiv ℝ H ∘ g) := by
    have hs := (hg u).continuousAt.tendsto.eventually (hH.eventually (by simp))
    filter_upwards [hs] with y hy
    exact ((((hy.differentiableAt (by norm_num)).hasFDerivAt).comp y
      (hg y)).const_smul c).fderiv
  have hd := (hH.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
  unfold hess
  rw [he.fderiv_eq,(M.hasFDerivAt.comp u (hd.hasFDerivAt.comp u (hg u))).fderiv]
  rfl

lemma affine_bound {g : E → F} {L : E →L[ℝ] F} {H : F → G} {u : E}
    (hg : ∀ y, HasFDerivAt g L y) (hH : ContDiffAt ℝ 2 H (g u)) {c B A : ℝ}
    (hc : 0 ≤ c) (hA : 0 ≤ A) (hL : ∀ v, ‖L v‖ ≤ A * ‖v‖)
    (hB : ‖hess H (g u)‖ ≤ B) :
    ‖hess (fun y => c • H (g y)) u‖ ≤ c * B * A^2 := by
  have hb := (norm_nonneg (hess H (g u))).trans hB
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro v
  apply ContinuousLinearMap.opNorm_le_bound _ (by positivity)
  intro w
  rw [affine_second hg hH,norm_smul,Real.norm_of_nonneg hc]
  refine (mul_le_mul_of_nonneg_left ((hess H (g u) (L v)).le_opNorm (L w)) hc).trans ?_
  have ht := ((hess H (g u)).le_opNorm (L v)).trans
    (mul_le_mul hB (hL v) (norm_nonneg _) hb)
  refine (mul_le_mul_of_nonneg_left
    (mul_le_mul ht (hL w) (norm_nonneg _) (by positivity)) hc).trans_eq ?_
  ring

lemma hess_eq {f g : E → G} {u : E} (h : f =ᶠ[𝓝 u] g) : hess f u = hess g u :=
  h.fderiv.fderiv_eq

end


end Szego.Geometry.Para.Direct
