import SzegoDomain.CollarHessianKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def secondKernel (v w : V) (q : V × V) :=
  fderiv ℝ (firstKernel v) q (w,0)

lemma second_apply (v w : V) {q : V × V} (hq : q.1 ≠ q.2) :
    secondKernel v w q =
      fderiv ℝ (fderiv ℝ (kernelPair (coords d))) q (w,0) (v,0) := by
  let L := ContinuousLinearMap.apply ℝ (Ops d) (v,(0:V))
  have hh := ((kernelPair_smooth (coords d) hq).fderiv_right
    (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).differentiableAt (by simp)
  exact DFunLike.congr_fun (L.hasFDerivAt.comp q hh.hasFDerivAt).fderiv (w,0)

lemma generic_bound {X Y : Type}
    [NormedAddCommGroup X] [NormedSpace ℝ X] [FiniteDimensional ℝ X]
    [NormedAddCommGroup Y] [NormedSpace ℝ Y] {f : X × X → Y}
    (hf : ∀ z : X, ‖z‖ = 1 → ContDiffAt ℝ ∞ f (0,z)) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : X, ‖z‖ = 1 → ∀ v w : X, ‖v‖ = 1 → ‖w‖ = 1 →
      ‖fderiv ℝ (fderiv ℝ f) (0,z) (w,0) (v,0)‖ ≤ A := by
  let H := fderiv ℝ (fderiv ℝ f)
  have hc : ContinuousOn (fun z => H (0,z)) (sphere 0 1) := by
    intro z hz
    have hh := ((hf z (mem_sphere_zero_iff_norm.mp hz)).fderiv_right
      (by simp : (∞:ℕ∞ω)+1 ≤ ∞)).continuousAt_fderiv (by simp)
    exact (hh.comp (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
  obtain ⟨A,hA⟩ := (isCompact_sphere (0:X) 1).exists_bound_of_continuousOn
    (f := fun z : X => H (0,z)) hc
  refine ⟨|A|,abs_nonneg _,fun z hz v w hv hw => ?_⟩
  have hv' : ‖(v,(0:X))‖ = 1 := by rw [Prod.norm_def];simp [hv]
  have hw' : ‖(w,(0:X))‖ = 1 := by rw [Prod.norm_def];simp [hw]
  have hh := (H (0,z) (w,0)).le_opNorm (v,(0:X))
  have hg := (H (0,z)).le_opNorm (w,(0:X))
  rw [hv',mul_one] at hh
  rw [hw',mul_one] at hg
  exact hh.trans (hg.trans ((hA z (mem_sphere_zero_iff_norm.mpr hz)).trans (le_abs_self _)))

lemma second_sphere :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ z : Space d, ‖z‖ = 1 → ∀ v w : Space d, ‖v‖ = 1 → ‖w‖ = 1 →
      ‖secondKernel v w (0,z)‖ ≤ A := by
  have hn (z : V) (hz : ‖z‖ = 1) : ((0:V),z).1 ≠ ((0:V),z).2 :=
    (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)).symm
  obtain ⟨A,hA,he⟩ := generic_bound (f := kernelPair (coords d))
    (fun z hz => kernelPair_smooth _ (hn z hz))
  refine ⟨A,hA,fun z hz v w hv hw => ?_⟩
  rw [second_apply v w (hn z hz)]
  exact he _ hz _ _ hv hw

theorem second_size (hd : 0 < d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ x y : V, x ≠ y → ∀ v w : V, ‖v‖ = 1 → ‖w‖ = 1 →
      ‖secondKernel v w (x,y)‖ ≤ A / ‖y-x‖^(d+1) := by
  obtain ⟨A,hA,hh⟩ := second_sphere (d := d)
  refine ⟨A,hA,fun x y hxy v w hv hw => ?_⟩
  let z := ‖y-x‖⁻¹ • (y-x)
  have hz : ‖z‖ = 1 := direction_unit (sub_ne_zero.mpr hxy.symm)
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hxy.symm)
  have hn : ((0:V),z).1 ≠ ((0:V),z).2 :=
    (norm_ne_zero_iff.mp (hz.trans_ne one_ne_zero)).symm
  have he : affinePair x ‖y-x‖ (0,z) = (x,y) := by
    apply Prod.ext
    · change ‖y-x‖ • (0:V) + x = x
      rw [smul_zero,zero_add]
    · change ‖y-x‖ • z + x = y
      unfold z
      rw [smul_inv_smul₀ hp.ne',sub_add_cancel]
  rw [← he,secondKernel,second_scale x v hd hp hn,smul_apply,norm_smul,
    Real.norm_of_nonneg (by positivity),div_eq_inv_mul]
  exact mul_le_mul_of_nonneg_left (hh z hz v w hv hw) (by positivity)


end Szego.Geometry.Pole
