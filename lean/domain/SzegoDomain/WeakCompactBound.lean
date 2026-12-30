import SzegoDomain.WeakCompactOperator

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

lemma Schur.subordinate (h : Schur D K A) (hm : Measurable (Function.uncurry L))
    (hb : ∀ x y, ‖L x y‖ ≤ ‖K x y‖) : Schur D L A := by
  refine ⟨h.pos,hm,fun x hx => ?_,fun y hy => ?_⟩
  · have hi : Integrable (fun y => ‖L x y‖) D.surfaceMeasure :=
      (h.row _ hx).1.mono (hm.comp measurable_prodMk_left).norm.aestronglyMeasurable
        (Eventually.of_forall fun y => by simp only [norm_norm];exact hb _ _)
    exact ⟨hi,(integral_mono hi (h.row _ hx).1 (hb x)).trans (h.row _ hx).2⟩
  · have hi : Integrable (fun x => ‖L x y‖) D.surfaceMeasure :=
      (h.col _ hy).1.mono (hm.comp measurable_prodMk_right).norm.aestronglyMeasurable
        (Eventually.of_forall fun x => by simp only [norm_norm];exact hb _ _)
    exact ⟨hi,(integral_mono hi (h.col _ hy).1 (fun x => hb x y)).trans (h.col _ hy).2⟩

lemma dominated {w : V → V → ℝ} (hd : 2 ≤ d)
    (hm : Measurable (Function.uncurry K)) (hA : 0 < A)
    (hw : ∀ x ∈ D.boundary, Integrable (w x) D.surfaceMeasure ∧
      (∫ y, w x y ∂D.surfaceMeasure) ≤ A)
    (hs : ∀ x y, w x y = w y x)
    (hb : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, x ≠ y → ‖K x y‖ ≤ w x y) :
    Schur D K A := by
  have aux (x) (hx : x ∈ D.boundary) (g : V → ℝ) (hg : Measurable g) (hn : ∀ y, 0 ≤ g y)
      (he : ∀ y ∈ D.boundary, x ≠ y → g y ≤ w x y) :
      Integrable g D.surfaceMeasure ∧ (∫ y, g y ∂D.surfaceMeasure) ≤ A := by
    have hu : g ≤ᵐ[D.surfaceMeasure] w x := by
      filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
        (by rwa [D.frontier_inner])] with y hy hxy
      exact he _ hy hxy
    have hi : Integrable g D.surfaceMeasure := (hw _ hx).1.mono' hg.aestronglyMeasurable
      (hu.mono fun y hy => by rw [Real.norm_of_nonneg (hn _)];exact hy)
    exact ⟨hi,(integral_mono_ae hi (hw _ hx).1 hu).trans (hw _ hx).2⟩
  refine ⟨hA,hm,fun x hx => aux x hx _ (hm.comp measurable_prodMk_left).norm
    (fun _ => norm_nonneg _) (hb x hx),fun y hy => aux y hy _
      (hm.comp measurable_prodMk_right).norm (fun _ => norm_nonneg _) ?_⟩
  exact fun x hx hn => (hb x hx y hy (Ne.symm hn)).trans_eq (hs x y)

theorem schur_bound (D : SmoothDomain d) (hd : 2 ≤ d) : ∃ A, Schur D (kernelSum D 0) A := by
  obtain ⟨C,hC,hk⟩ := size_bound D hd
  obtain ⟨B,hB⟩ := newton_bound D hd
  refine ⟨C*(|B|+1),dominated (w := fun x y => C * newton x y d) hd
    (measurableSum D 0) (by positivity) ?_ ?_ hk⟩
  · intro x hx
    refine ⟨((smooth_surface D hd).weak_singular x (by rwa [D.frontier_inner])).const_mul C,?_⟩
    rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left ((hB _ hx).trans ((le_abs_self _).trans (lt_add_one _).le)) hC.le
  · intro x y
    rw [newton,newton,norm_sub_rev]

def wallK (D : SmoothDomain d) (hd : 2 ≤ d) : OperatorWall D →L[ℝ] OperatorWall D :=
  (schur_bound D hd).choose_spec.operator

theorem wallK_ae (D : SmoothDomain d) (hd : 2 ≤ d) (u : OperatorWall D) :
    (wallK D hd u : V → Ops d) =ᶠ[ae D.surfaceMeasure] integralOp D 0 u :=
  (schur_bound D hd).choose_spec.operator_ae _

theorem wallK_int (D : SmoothDomain d) (hd : 2 ≤ d) (u : OperatorWall D) :
    ∀ᵐ x ∂D.surfaceMeasure, Integrable (fun y => kernelSum D 0 x y * u y) D.surfaceMeasure :=
  (schur_bound D hd).choose_spec.integrable _


end Szego.Geometry.KS.Weak
