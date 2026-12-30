import SzegoDomain.MainTheorems

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Variation
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {a : Space d} {ha : a ∈ D.inner}

lemma det_of_quadratic {A : Ops d} (hA : ∀ q : Spin d, q ≠ 0 → 0 < quadratic q A) :
    A.det ≠ 0 := by
  have hk : A.toLinearMap.ker = ⊥ := by
    apply LinearMap.ker_eq_bot'.mpr
    intro q hq
    by_contra hn
    have hh := hA q hn
    change A q = 0 at hq
    rw [quadratic_apply,hq] at hh
    simp at hh
  obtain ⟨g,hg⟩ := LinearMap.exists_leftInverse_of_injective _ hk
  have hdet : LinearMap.det g * LinearMap.det A.toLinearMap = 1 := by
    rw [← LinearMap.det_comp,hg,LinearMap.det_id]
  exact right_ne_zero_of_mul_eq_one hdet

lemma positive_identity (q : Spin d) (hq : q ≠ 0) : 0 < quadratic q 1 := by
  rw [quadratic_apply]
  change 0 < ∑ i, q i*q i
  obtain ⟨i,hi⟩ := Function.ne_iff.mp hq
  exact Finset.sum_pos' (fun _ _ => mul_self_nonneg _) ⟨i,Finset.mem_univ i,
    mul_self_pos.mpr hi⟩

lemma quadratic_path {A : Ops d} (hA : ∀ q : Spin d, q ≠ 0 → 0 < quadratic q A)
    {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    ((1-t) • (1:Ops d) + t • A).det ≠ 0 := by
  apply det_of_quadratic
  intro q hq
  rw [map_add,map_smul,map_smul,smul_eq_mul,smul_eq_mul]
  have hI := positive_identity q hq
  have ha := hA q hq
  rcases ht.1.eq_or_lt with hz|hp
  · rw [← hz,zero_mul,add_zero,sub_zero,one_mul];exact hI
  · exact add_pos_of_nonneg_of_pos (mul_nonneg (sub_nonneg.mpr ht.2) hI.le) (mul_pos hp ha)

theorem positive_quadratic_det {A : Ops d} (hA : ∀ q : Spin d, q ≠ 0 → 0 < quadratic q A) :
    0 < A.det := by
  let path (t : ℝ) := (1-t) • (1:Ops d) + t • A
  have hc : Continuous path := by unfold path;fun_prop
  have ht : Continuous (fun t => (path t).det) := (smooth_det d).continuous.comp hc
  have h₀ : (0:ℝ) ∈ Icc (0:ℝ) 1 := ⟨le_rfl,zero_le_one⟩
  have h₁ : (1:ℝ) ∈ Icc (0:ℝ) 1 := ⟨zero_le_one,le_rfl⟩
  have he : (path 0).det = 1 := by
    simp only [path,sub_zero,one_smul,zero_smul,add_zero]
    exact map_one (LinearMap.det (A := ℝ) (M := Spin d))
  have hf : path 1 = A := by simp [path]
  by_contra! h
  obtain ⟨t,ht',hz⟩ := isPreconnected_Icc.intermediate_value h₁ h₀ ht.continuousOn
    (show (0:ℝ) ∈ Icc (path 1).det (path 0).det by rw [he,hf];exact ⟨h,zero_le_one⟩)
  exact quadratic_path hA ht' hz

theorem diagonal_det_pos (hd : 0 < d) (ha : a ∈ D.inner) :
    0 < (szegoKernel D ha a).det :=
  positive_quadratic_det (fun q hq => by rw [quadratic_apply];exact diagonal_pos hd ha hq)

theorem kernel_det_pos (hd : 0 < d) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hu : ∀ y ∈ D.inner, IsUnit (szegoKernel D ha y)) (hx : x ∈ D.inner) :
    0 < (szegoKernel D ha x).det := by
  have he : ContinuousOn (szegoKernel D ha) D.inner := fun _ hy =>
    (szego_interior D hd ha hy).1.continuousAt.continuousWithinAt
  have ht : ContinuousOn (fun y => (szegoKernel D ha y).det) D.inner :=
    (smooth_det d).continuous.comp_continuousOn he
  by_contra! h
  obtain ⟨y,hy,hz⟩ := hc.intermediate_value hx ha ht
    (show (0:ℝ) ∈ Icc (szegoKernel D ha x).det (szegoKernel D ha a).det from
      ⟨h,(diagonal_det_pos hd ha).le⟩)
  exact det_nonzero (hu _ hy) hz

end Szego.Geometry.Variation
