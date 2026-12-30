import SzegoDomain.SmoothDeterminant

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

def matrixTrace (d : ℕ) : Ops d →L[ℝ] ℝ := ∑ i, entry i i

lemma other_moved {ι : Type} (σ : Equiv.Perm ι) (hσ : σ ≠ 1) (i : ι) :
    ∃ j, j ≠ i ∧ σ j ≠ j := by
  by_contra! h
  apply hσ
  ext j
  change σ j = j
  by_cases hj : j = i
  · subst j
    by_contra hi
    exact hi (σ.injective (h _ hi))
  · exact h j hj

lemma cofactor_at_one (σ : Equiv.Perm (Blade d)) (hσ : σ ≠ 1) (i : Blade d) :
    (∏ j ∈ Finset.univ.erase i, entry j (σ j) (1 : Ops d)) = 0 := by
  obtain ⟨j,hj,he⟩ := other_moved σ hσ i
  refine Finset.prod_eq_zero (Finset.mem_erase.mpr ⟨hj,Finset.mem_univ j⟩) ?_
  change (Pi.single j (1:ℝ) : Spin d) (σ j) = 0
  exact Pi.single_eq_of_ne he _

lemma det_identity_deriv {u : ℝ → Ops d} {v : Ops d} (hu : HasDerivAt u v 0)
    (h0 : u 0 = 1) : HasDerivAt (fun t => (u t).det) (matrixTrace d v) 0 := by
  let T := fun (σ : Equiv.Perm (Blade d)) => (↑(Equiv.Perm.sign σ : ℤ) : ℝ) *
    (∑ i, (∏ j ∈ Finset.univ.erase i, entry j (σ j) (u 0)) • entry i (σ i) v)
  have he : (∑ σ, T σ) = matrixTrace d v := by
    rw [Finset.sum_eq_single_of_mem 1 (Finset.mem_univ _) ?_]
    · have hone (j : Blade d) : entry j j (1 : Ops d) = 1 := by
        change (Pi.single j (1:ℝ) : Spin d) j = 1
        exact Pi.single_eq_same _ _
      simp [T,h0,hone,matrixTrace,sum_apply]
    · intro σ _ hn
      simp only [T,h0,fun i => cofactor_at_one σ hn i,zero_smul,Finset.sum_const_zero,mul_zero]
  rw [← he]
  simp_rw [det_expand]
  apply HasDerivAt.fun_sum
  intro σ _
  apply HasDerivAt.const_mul
  apply HasDerivAt.fun_finsetProd
  intro i _
  exact (entry i (σ i)).hasFDerivAt.comp_hasDerivAt 0 hu

lemma det_multiply (u v : Ops d) : (u*v).det = u.det * v.det :=
  map_mul (LinearMap.det (A := ℝ)) u.toLinearMap v.toLinearMap

lemma log_det_deriv {u : ℝ → Ops d} {v : Ops d} (hu : HasDerivAt u v 0)
    {w : Ops d} (hw : w * u 0 = 1) :
    HasDerivAt (fun t => Real.log (u t).det) (matrixTrace d (w*v)) 0 := by
  have hi := det_identity_deriv (hu.const_mul w) hw
  have he : w.det * (u 0).det = 1 := by
    rw [← det_multiply,hw]
    exact map_one (LinearMap.det (A := ℝ) (M := Spin d))
  have hn : (u 0).det ≠ 0 := right_ne_zero_of_mul_eq_one he
  have hm := ((smooth_det d).differentiable (by simp) (u 0)).hasFDerivAt.comp_hasDerivAt 0 hu
  simp_rw [det_multiply] at hi
  have hd := hi.unique (hm.const_mul w.det)
  rw [hd,show w.det = (u 0).det⁻¹ from eq_inv_of_mul_eq_one_left he,inv_mul_eq_div]
  exact hm.log hn

end KS
end Szego.Geometry
