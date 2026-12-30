import SzegoDomain.WallTesting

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

variable {a : Space d → ℝ}

lemma normal_pd {N : V → V} {G : V → Ops d} {y : V} (hg : DifferentiableAt ℝ G y)
    (hr : rightD (axes d) (coords d ∘ axes d) G y = 0) (i : Fin d) :
    (∑ j, along (tangent N j i) (fun z => G z * coords d (axes d j)) y) =
      pd (axes d i) G y * coords d (N y) := by
  have he (j : Fin d) :
      along (tangent N j i) (fun z => G z * coords d (axes d j)) y =
        pd (axes d i) G y * (⟪N y,axes d j⟫ • coords d (axes d j)) -
          ⟪axes d i,N y⟫ • (pd (axes d j) G y * coords d (axes d j)) := by
    have hp := pd_mul hg (differentiableAt_const (c := coords d (axes d j))) (tangent N j i y)
    unfold pd at hp
    rw [along,hp,fderiv_const_apply]
    simp only [tangent,map_sub,map_smul,pd,zero_apply,smul_zero,sub_self,mul_zero,add_zero,
      sub_mul,smul_mul_assoc,mul_smul_comm,real_inner_comm (N y) (axes d j)]
  simp_rw [he]
  rw [Finset.sum_sub_distrib,← Finset.mul_sum,expand_frame,← Finset.smul_sum]
  change _ - _ • (rightD (axes d) (coords d ∘ axes d) G y) = _
  rw [hr,smul_zero,sub_zero]

lemma pair_swap_pd (hd : 0 < d) {x y : V} (hn : x ≠ y) (v : V) :
    fderiv ℝ (kernelPair (coords d)) (x,y) (v,0) =
      -pd v (cauchy (coords d) d x) y := by
  rw [pair_derivative _ hd hn,(cauchy_deriv hd hn _).2,(cauchy_deriv hd hn.symm _).2,
    ← neg_sub x y,norm_neg,map_neg,inner_neg_left,neg_smul]
  simp only [smul_neg,neg_neg]

lemma layer_reg_pd (D : SmoothDomain d) {F : V → Ops d} (hf : Integrable F D.surfaceMeasure)
    {x : V} (hx : x ∉ D.boundary) (v : V) :
    ContDiffAt ℝ ∞ (layer D (coords d) F) x ∧
    pd v (layer D (coords d) F) x =
      ∫ y, fderiv ℝ (kernelPair (coords d)) (x,y) (v,0) * F y ∂D.surfaceMeasure := by
  classical
  let w := D.boundary.indicator F
  let W : Set (V × V) := {p | p.1 ≠ p.2}
  have ho : IsOpen W := isOpen_ne_fun continuous_fst continuous_snd
  have hk : ContDiffOn ℝ ∞ (kernelPair (coords d)) W :=
    fun _ h => (kernelPair_smooth _ h).contDiffWithinAt
  have hs := D.isCompact_boundary
  have hw : Integrable w D.surfaceMeasure := hf.indicator hs.measurableSet
  have hn : ∀ y ∉ D.boundary, w y = 0 := fun _ hy => indicator_of_notMem hy _
  have hu (z) (hz : z ∈ D.boundaryᶜ) (y) (hy : y ∈ D.boundary) : (z,y) ∈ W :=
    fun e => hz ((show z = y from e).symm ▸ hy)
  let B := ContinuousLinearMap.mul ℝ (Ops d)
  have eq : layer D (coords d) F = fun z => ∫ y, B (kernelPair (coords d) (z,y)) (w y)
      ∂D.surfaceMeasure := by
    funext z
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [show w y = F y from indicator_of_mem hy F]
    rfl
  have hu' := hs.isClosed.isOpen_compl
  rw [eq]
  refine ⟨(contDiffOn_integral_clm_apply ho hk hs hw hn B hu' hu).contDiffAt (hu'.mem_nhds hx),?_⟩
  rw [pd,fderiv_integral_clm_apply_apply ho hk hs hw hn B hu' hu hx v]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [show w y = F y from indicator_of_mem hy F]
  rfl

end KS
end Szego.Geometry
