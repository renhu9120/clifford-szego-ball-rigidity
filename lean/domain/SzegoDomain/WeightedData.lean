import SzegoDomain.DiagonalRigidity
import Mathlib.Analysis.Distribution.AEEqOfIntegralContDiff

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

abbrev SmoothData (d : ℕ) := {φ : Space d → Ops d // ContDiff ℝ ∞ φ}

lemma weighted_l2 (D : SmoothDomain d) (k : OperatorWall D) (φ : SmoothData d) :
    MemLp (fun y => k y * φ.val y) 2 D.surfaceMeasure := by
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn
    φ.property.continuous.continuousOn
  have hm : MemLp φ.val ⊤ D.surfaceMeasure :=
    MemLp.of_bound φ.property.continuous.aestronglyMeasurable C
      (D.ae_mem_boundary.mono fun y hy => hC y hy)
  exact (Lp.memLp k).mul hm

def weighted (D : SmoothDomain d) (k : OperatorWall D) (φ : SmoothData d) : OperatorWall D :=
  (weighted_l2 D k φ).toLp _

lemma weighted_ae (D : SmoothDomain d) (k : OperatorWall D) (φ : SmoothData d) :
    (weighted D k φ : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => k y * φ.val y :=
  (weighted_l2 D k φ).coeFn_toLp

def weightedSpace (D : SmoothDomain d) (k : OperatorWall D) : Submodule ℝ (HilbertWall D) where
  carrier := range (toHilbert D ∘ weighted D k)
  zero_mem' := by
    let φ : SmoothData d := ⟨fun _ => 0,contDiff_const⟩
    have eq : weighted D k φ = 0 := by
      apply Lp.ext
      filter_upwards [weighted_ae D k φ,Lp.coeFn_zero (Ops d) 2 D.surfaceMeasure] with y hy hz
      exact hy.trans ((mul_zero _).trans hz.symm)
    exact ⟨φ,by rw [Function.comp_apply,eq,map_zero]⟩
  add_mem' := by
    rintro _ _ ⟨φ,rfl⟩ ⟨ψ,rfl⟩
    let u : SmoothData d := ⟨fun y => φ.val y + ψ.val y,φ.property.add ψ.property⟩
    refine ⟨u,?_⟩
    simp only [Function.comp_apply,← map_add]
    apply congrArg (toHilbert D)
    apply Lp.ext
    filter_upwards [weighted_ae D k u,weighted_ae D k φ,weighted_ae D k ψ,
      Lp.coeFn_add (weighted D k φ) (weighted D k ψ)] with y hu hp hq hs
    rw [hu,hs,Pi.add_apply,hp,hq,← mul_add]
  smul_mem' := by
    rintro r _ ⟨φ,rfl⟩
    let u : SmoothData d := ⟨fun y => r • φ.val y,(contDiff_const (c := r)).smul φ.property⟩
    refine ⟨u,?_⟩
    rw [Function.comp_apply,Function.comp_apply,← (toHilbert D).map_smul r (weighted D k φ)]
    apply congrArg (toHilbert D)
    apply Lp.ext
    filter_upwards [weighted_ae D k u,weighted_ae D k φ,Lp.coeFn_smul r (weighted D k φ)]
      with y hu hp hs
    rw [hu,hs,Pi.smul_apply,hp,← mul_smul_comm]

lemma wall_fundamental {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (D : SmoothDomain d) {f : V → B} (hi : Integrable f D.surfaceMeasure)
    (h : ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ → Integrable (fun y => ψ y • f y) D.surfaceMeasure →
        (∫ y, ψ y • f y ∂D.surfaceMeasure) = 0) :
    ∀ᵐ y ∂D.surfaceMeasure, f y = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
  intro ψ hψ _
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hψ.continuous.continuousOn
  exact h ψ hψ (hi.bdd_smul C hψ.continuous.aestronglyMeasurable
    (D.ae_mem_boundary.mono fun y hy => hC y hy))

set_option maxHeartbeats 270000 in
/-- Orthogonality to all weighted smooth data gives a pointwise equation.
Only L² integrability of the matrix weight is used. -/
lemma weighted_annihilator (D : SmoothDomain d) (k u : OperatorWall D)
    (ho : ∀ φ : SmoothData d, ⟪toHilbert D u, toHilbert D (weighted D k φ)⟫ = 0) :
    ∀ᵐ y ∂D.surfaceMeasure, trans d (u y) * k y = 0 := by
  have hi := inner_integrable D u k
  refine wall_fundamental D hi ?_
  intro ψ hψ hg
  let g := fun y => ψ y • (trans d (u y) * k y)
  let c := ∫ y, g y ∂D.surfaceMeasure
  let φ : SmoothData d := ⟨fun y => ψ y • trans d c,hψ.smul (contDiff_const (c := trans d c))⟩
  have he := ho φ
  rw [surface_inner] at he
  change Integrable g D.surfaceMeasure at hg
  let L := (Model.tr d).comp ((ContinuousLinearMap.mul ℝ (Ops d)).flip (trans d c))
  have hz : L c = 0 := by
    unfold c
    rw [← L.integral_comp_comm hg]
    refine Eq.trans (integral_congr_ae ?_) he
    filter_upwards [weighted_ae D k φ] with y hy
    rw [hy]
    change Model.tr d ((ψ y • (trans d (u y) * k y)) * trans d c) =
      Model.tr d (trans d (u y) * (k y * (ψ y • trans d c)))
    rw [smul_mul_assoc,mul_smul_comm,mul_smul_comm,mul_assoc]
  have ht : trans d c = 0 := by
    apply (axes_pairing d).definite (trans d c)
    change Model.tr d (trans d (trans d c) * trans d c) = 0
    rw [transpose_twice]
    exact hz
  change c = 0
  exact (transpose_twice c).symm.trans ((congrArg (trans d) ht).trans (map_zero _))

end Szego.Geometry
