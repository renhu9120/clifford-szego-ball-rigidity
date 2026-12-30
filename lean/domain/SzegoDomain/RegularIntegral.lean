import SzegoDomain.OperatorLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

lemma regular_apply (D : SmoothDomain d) {H : V × V → Ops d} (h : ContDiff ℝ ∞ H)
    (f : WallMap D) : ContDiff ℝ ∞ (applyKernel D H f) := by
  rw [← contDiffOn_univ]
  exact contDiffOn_integral_clm_apply isOpen_univ h.contDiffOn D.isCompact_boundary
    (D.integrable_of_continuousOn (zeroOff_cont D f)) (fun _ hy => dite_eq_right hy)
    (ContinuousLinearMap.mul ℝ (Ops d)) isOpen_univ (fun _ _ _ _ => mem_univ _)

lemma regular_along (D : SmoothDomain d) {H : V × V → Ops d} (h : ContDiff ℝ ∞ H)
    (f : WallMap D) (X : V → V) (x : V) :
    along X (applyKernel D H f) x =
      ∫ y, fderiv ℝ H (x,y) (X x,0) * zeroOff D f y ∂D.surfaceMeasure :=
  fderiv_integral_clm_apply_apply isOpen_univ h.contDiffOn D.isCompact_boundary
    (D.integrable_of_continuousOn (zeroOff_cont D f)) (fun _ hy => dite_eq_right hy)
    (ContinuousLinearMap.mul ℝ (Ops d)) isOpen_univ (fun _ _ _ _ => mem_univ _)
    (mem_univ x) (X x)

lemma regular_product {H : V × V → Ops d} (h : ContDiff ℝ ∞ H)
    {f : V → Ops d} (hf : ContDiff ℝ ∞ f) (X : V → V) (x y : V) :
    joint X H (x,y) * f y + H (x,y) * along X f y -
      along X (fun z => H (x,z) * f z) y = fderiv ℝ H (x,y) (X x,0) * f y := by
  have hk := ((h.differentiable (by simp) (x,y)).hasFDerivAt).comp y
    ((hasFDerivAt_const (𝕜 := ℝ) x y).prodMk (hasFDerivAt_id (𝕜 := ℝ) y))
  have hk' : DifferentiableAt ℝ (fun z => H (x,z)) y := hk.differentiableAt
  have he : fderiv ℝ (fun z => H (x,z)) y (X y) = fderiv ℝ H (x,y) (0,X y) :=
    DFunLike.congr_fun hk.fderiv _
  have hp := pd_mul hk' (hf.differentiable (by simp) y) (X y)
  unfold pd at hp
  unfold joint along
  rw [hp,he,show (X (x,y).1,X (x,y).2) = (X x,(0:V)) + (0,X y) by simp,
    map_add,add_mul]
  abel

theorem commute (D : SmoothDomain d) {N : V → V} (hs : ContDiff ℝ ∞ N)
    (hn : EqOn N D.normal D.boundary) (i j : Fin d)
    {H J : V × V → Ops d} (h : ContDiff ℝ ∞ H) (hj : ContDiff ℝ ∞ J)
    (he : ∀ p, joint (tangent N i j) H p = J p)
    {f : V → Ops d} (hf : ContDiff ℝ ∞ f) :
    along (tangent N i j) (applyKernel D H (restrictWall D hf.continuous.continuousOn)) =
      fun x => applyKernel D J (restrictWall D hf.continuous.continuousOn) x +
        applyKernel D H (restrictWall D (along_smooth (tangent_smooth hs i j) hf).continuous.continuousOn) x := by
  funext x
  let X := tangent N i j
  have hx := tangent_smooth hs i j
  have hc : ContDiff ℝ ∞ (fun y => (x,y)) := (contDiff_const (c := x)).prodMk (contDiff_id (E := V))
  have hm : ContDiff ℝ ∞ (fun y => H (x,y) * f y) := (h.comp hc).mul hf
  have hi := D.integrable_of_continuousOn (along_smooth hx hm).continuous.continuousOn
  have hi' (L : V × V → Ops d) (hl : ContDiff ℝ ∞ L) (u : WallMap D) :
      Integrable (fun y => L (x,y) * zeroOff D u y) D.surfaceMeasure :=
    D.integrable_of_continuousOn ((hl.comp hc).continuous.continuousOn.mul (zeroOff_cont D u))
  rw [regular_along D h,applyKernel,applyKernel,← integral_add (hi' _ hj _) (hi' _ h _),
    ← sub_zero (∫ y, _ + _ ∂D.surfaceMeasure),← tangent_integral D hn hm i j,
    ← integral_sub (f := fun y => J (x,y) * zeroOff D _ y + H (x,y) * zeroOff D _ y) _ hi]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [zeroOff_on _ hy,zeroOff_on _ hy,← he]
  exact (regular_product h hf X x y).symm
  exact (hi' _ hj _).add (hi' _ h _)

end KS
end Szego.Geometry
