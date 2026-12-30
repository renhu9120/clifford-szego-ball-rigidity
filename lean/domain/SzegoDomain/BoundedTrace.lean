import SzegoDomain.Excess

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma size_bound (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, x ≠ y →
      ‖kernelSum D 0 x y‖ ≤ C * newton x y d := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hr := s.pos
  let M := 1*kernelBound d r + 2*scalarC d r 0 1 * ‖(1:Ops d)‖
  let C := |M| + 2 * (2*r)⁻¹ * ‖(1:Ops d)‖ + 1
  have hC : 0 < C := by unfold C;positivity
  refine ⟨C,hC,?_⟩
  intro x hx y hy hn
  have ht : ‖compensated D (fun _ => 1) 0 x y‖ ≤ M * newton x y d := by
    apply le_of_tendsto (comp_tendsto D (fun _ => 1) hn).norm
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t hp ht
    exact comp_bound s hd hx hy hp ht hn le_rfl zero_le_one (by simp) (by simp) (by simp)
  have hf := flux_bound s hd le_rfl hr hy hx hn.symm
  rw [zero_pow (by omega : d-1 ≠ 0),div_zero,add_zero,
    show newton y x d = newton x y d by unfold newton;rw [norm_sub_rev]] at hf
  simp only [compensated,one_smul,mul_one] at ht
  have h := norm_sub_le_norm_sub_add_norm_sub (kernelSum D 0 x y)
    ((2 * flux D.normal (offset D 0 y) x d) • (1 : Ops d)) 0
  rw [sub_zero,sub_zero,norm_smul,norm_mul,Real.norm_of_nonneg
    (by norm_num : (0:ℝ) ≤ 2)] at h
  have hp : 0 ≤ newton x y d := by unfold newton;positivity
  have hh := mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left hf
    (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg (1 : Ops d))
  unfold C
  linarith only [ht,h,hh,mul_le_mul_of_nonneg_right (le_abs_self M) hp,hp]

lemma datum_cont (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    ContinuousOn (cauchyDatum D a) D.boundary := by
  have hn (y : V) (hy : y ∈ D.boundary) : y ≠ a :=
    fun he => (show D.ρ a < 0 from ha).ne (he ▸ hy)
  exact (weight_cont D _).mul (show ContinuousOn (cauchy (coords d) d a) D.boundary from
    fun y hy => (cauchy_smooth _ (hn y hy)).continuousAt.continuousWithinAt)

theorem kernel_bounded (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∃ b : ℝ, ∀ᵐ x ∂D.surfaceMeasure, ‖(szegoTrace D ha).val x‖ ≤ b := by
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  obtain ⟨A,hA⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (datum_cont D ha)
  have hp : 0 < d := by omega
  have hσ := sphereArea_pos hp
  let k := (szegoTrace D ha).val
  let f := fun y => ‖k y‖
  have hi : Integrable f D.surfaceMeasure := (trace_mass D hp ha).1.norm
  have hf : Integrable (fun p : V × V => newton p.1 p.2 d * f p.2) (doubleWall D) := by
    refine (weak_product D hd hi).swap.congr (Eventually.of_forall fun p => ?_)
    change newton p.2 p.1 d * f p.2 = _
    unfold newton
    rw [norm_sub_rev]
  refine integral_domination D hd hi (fun _ => norm_nonneg _) (abs_nonneg A)
    (div_pos hC hσ) ?_
  filter_upwards [kernel_equation D hd ha,D.ae_mem_boundary,hf.prod_right_ae] with x hx hy h1
  have hu : Integrable (fun y => newton x y d * f y) D.surfaceMeasure := h1
  have h2 : ‖integralOp D 0 k x‖ ≤ C * ∫ y, newton x y d * f y ∂D.surfaceMeasure := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hu.const_mul C)
    filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
      (by rwa [D.frontier_inner])] with y hz hn
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hk x hy y hz hn) (norm_nonneg _))
  have he : sphereArea d • k x = sphereArea d • cauchyDatum D a x - integralOp D 0 k x :=
    eq_sub_of_add_eq' hx
  have h3 := (congrArg norm he).le.trans (norm_sub_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hσ.le] at h3
  apply (mul_le_mul_iff_right₀ hσ).mp
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hσ.ne']
  exact h3.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((hA x hy).trans (le_abs_self A)) hσ.le) h2)

end KS
end Szego.Geometry
