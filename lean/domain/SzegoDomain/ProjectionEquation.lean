import SzegoDomain.SmoothSource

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

variable {v : OperatorWall D} {x : Space d}

lemma smooth_cost (h : NormalFactor D a) (hd : 2 ≤ d) (f : Ambient d)
    (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] f.val) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D.boundary,
      Integrable (radialCost D v x ((normalData h f).val x)) D.surfaceMeasure ∧
      (∫ y, radialCost D v x ((normalData h f).val x) y ∂D.surfaceMeasure) ≤ C := by
  obtain ⟨L,hl⟩ := ((normalData h f).approx h).lipschitz
  obtain ⟨M,hm⟩ := newton_bound D hd
  let A := ‖coords d‖ * (L:ℝ)
  have hA : 0 ≤ A := by unfold A;positivity
  refine ⟨A* |M|,by positivity,fun x hx => ?_⟩
  let F := radialCost D v x ((normalData h f).val x)
  have h1 : x ∈ frontier D.inner := by rwa [D.frontier_inner]
  have hn := (smooth_surface D hd).weak_singular x h1
  have hh : ∀ᵐ y ∂D.surfaceMeasure, ‖F y‖ ≤ A * newton x y d := by
    filter_upwards [hv,D.ae_mem_boundary,(smooth_surface D hd).nonatomic x h1] with y hy hw he
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr he)
    have h0 : ‖(normalData h f).val y - (normalData h f).val x‖ ≤ L * ‖x-y‖ := by
      have ht := hl.dist_le_mul _ hw _ hx
      rw [zeroOff_on _ hw,zeroOff_on _ hx,dist_eq_norm,dist_eq_norm,norm_sub_rev y x] at ht
      exact ht
    have heq : f.val y - normalMatrix D y * (normalData h f).val x =
        normalMatrix D y * ((normalData h f).val y - (normalData h f).val x) := by
      rw [mul_sub,show (normalData h f).val y = normalMatrix D y * f.val y from
        congrArg (· * f.val y) (congrArg (coords d) (h.onWall hw)),← mul_assoc,Pole.normal_sq D hw,one_mul]
    unfold F radialCost
    rw [hy,heq,Real.norm_of_nonneg (by positivity)]
    refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul (normal_size D hw) h0 (norm_nonneg _) (norm_nonneg (coords d))))
      (by positivity : 0 ≤ 1/‖x-y‖^(d-1))).trans_eq ?_
    unfold A newton
    rw [show ‖x-y‖^(d-1) = ‖x-y‖^(d-2)*‖x-y‖ by
      rw [← pow_succ,show d-2+1=d-1 by omega]]
    field_simp
  have hi : Integrable F D.surfaceMeasure := by
    refine (hn.const_mul A).mono' ?_ hh
    unfold F radialCost
    have hv' := (Lp.aestronglyMeasurable v).sub
      ((normal_bounded D).aestronglyMeasurable.mul
        (aestronglyMeasurable_const (b := (normalData h f).val x)))
    exact (show Measurable (fun y => 1/‖x-y‖^(d-1)) by fun_prop).aestronglyMeasurable.mul hv'.norm
  refine ⟨hi,((norm_integral_le_of_norm_le (hn.const_mul A) hh).trans ?_).trans' (le_abs_self _)⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left ((hm _ hx).trans (le_abs_self _)) hA

lemma projection_eq (h : NormalFactor D a) (hd : 2 ≤ d) (f : Ambient d)
    (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] f.val) :
    ∀ᵐ y ∂D.surfaceMeasure, integralOp D 0 (szegoProjection D v) y +
      sphereArea d • szegoProjection D v y = zeroOff D (projectedSource h hd f) y := by
  obtain ⟨r,s⟩ := smooth_rolling D
  obtain ⟨C,hC,hb⟩ := smooth_cost h hd f hv
  have he := localized_eq D hd (szegoProjection D v) (θ := fun _ => 1) contDiff_const
    (zeroOff D (projectedSource h hd f)) (A := fieldCost d*C)
  simp only [one_smul] at he
  apply he
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)]
      with t ht hr
    intro y hy
    exact ((radial_limit_value s hd v hy (hb _ hy).1).2 t ht hr).trans
      (mul_le_mul_of_nonneg_left (hb _ hy).2 (by unfold fieldCost;positivity))
  · intro y hy
    rw [zeroOff_on _ hy,source_integral h hd f hv hy]
    simpa only [offset,zero_smul,add_zero] using (radial_limit_value s hd v hy (hb _ hy).1).1

lemma bounded_equation (D : SmoothDomain d) (hd : 2 ≤ d) (k : OperatorWall D) (u : WallMap D)
    (he : ∀ᵐ y ∂D.surfaceMeasure, integralOp D 0 k y + sphereArea d • k y =
      sphereArea d • zeroOff D u y) :
    ∃ b : ℝ, ∀ᵐ x ∂D.surfaceMeasure, ‖k x‖ ≤ b := by
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  obtain ⟨A,hA⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (zeroOff_cont D u)
  have hp : 0 < d := by omega
  have hσ := sphereArea_pos hp
  let f := fun y => ‖k y‖
  have hi : Integrable f D.surfaceMeasure := (wallLp_int D k).norm
  have hf : Integrable (fun p : V × V => newton p.1 p.2 d * f p.2) (doubleWall D) := by
    refine (weak_product D hd hi).swap.congr (Eventually.of_forall fun p => ?_)
    change newton p.2 p.1 d * f p.2 = _
    unfold newton
    rw [norm_sub_rev]
  refine integral_domination D hd hi (fun _ => norm_nonneg _) (abs_nonneg A)
    (div_pos hC hσ) ?_
  filter_upwards [he,D.ae_mem_boundary,hf.prod_right_ae] with x hx hy h1
  have hu : Integrable (fun y => newton x y d * f y) D.surfaceMeasure := h1
  have h2 : ‖integralOp D 0 k x‖ ≤ C * ∫ y, newton x y d * f y ∂D.surfaceMeasure := by
    rw [← integral_const_mul]
    refine (norm_integral_le_integral_norm _).trans ?_
    apply integral_mono_of_nonneg (Eventually.of_forall fun _ => norm_nonneg _) (hu.const_mul C)
    filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
      (by rwa [D.frontier_inner])] with y hz hn
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hk x hy y hz hn) (norm_nonneg _))
  have he : sphereArea d • k x = sphereArea d • zeroOff D u x - integralOp D 0 k x :=
    eq_sub_of_add_eq' hx
  have h3 := (congrArg norm he).le.trans (norm_sub_le _ _)
  rw [norm_smul,norm_smul,Real.norm_of_nonneg hσ.le] at h3
  apply (mul_le_mul_iff_right₀ hσ).mp
  rw [mul_add,← mul_assoc,mul_div_cancel₀ _ hσ.ne']
  exact h3.trans (add_le_add (mul_le_mul_of_nonneg_left
    ((hA x hy).trans (le_abs_self A)) hσ.le) h2)

end KS
end Szego.Geometry
