import Mathlib.Analysis.ODE.ExistUnique
import SzegoDomain.BoundaryFlowChart

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open scoped NNReal

structure Extends (Ω : SmoothDomain 2) (w : E → E) : Prop where
  smooth : ContDiff ℝ ∞ w
  bound : ∀ y, ‖w y‖ ≤ 1
  orth : ∀ y, fderiv ℝ Ω.ρ y (w y) = 0
  wall : EqOn w (tangent Ω) Ω.boundary

lemma exists_field (Ω : SmoothDomain 2) : ∃ w, Extends Ω w := by
  obtain ⟨a,ha⟩ := normal_factor Ω
  let u := smoothNormal Ω a
  let w (x : E) := (2/(1+‖u x‖^2) : ℝ) • quarter (u x)
  have hc : ContDiff ℝ ∞ u := ha.smooth
  refine ⟨w,⟨?_,?_,?_,?_⟩⟩
  · exact ((contDiff_const (c := (2:ℝ))).div
      ((contDiff_const (c := (1:ℝ))).add (hc.norm_sq ℝ)) (fun x => by
        change 1 + ‖u x‖^2 ≠ 0; positivity)).smul
      (quarter.contDiff.comp hc)
  · intro x
    unfold w
    rw [norm_smul,Real.norm_of_nonneg (by positivity),quarter_norm,
      div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    nlinarith [sq_nonneg (‖u x‖-1)]
  · intro x
    unfold w
    change fderiv ℝ Ω.ρ x (_ • quarter (a x • gradient Ω.ρ x)) = _
    rw [← inner_gradient_left,map_smul,real_inner_smul_right,real_inner_smul_right,
      quarter_orthogonal,mul_zero,mul_zero]
  · intro x hx
    unfold w u
    rw [ha.onWall hx,Ω.norm_normal_of_mem_boundary hx,one_pow,show (2/(1+1):ℝ)=1 by norm_num,
      one_smul]
    rfl

variable {w : Space 2 → Space 2}

lemma Extends.lip (hw : Extends Ω w) {S : Set E} (hs : IsCompact S) :
    ∃ K, LipschitzOnWith K w S := by
  apply LocallyLipschitzOn.exists_lipschitzOnWith_of_compact hs
  intro y _
  obtain ⟨K,T,hT,he⟩ :=
    (hw.smooth.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).contDiffAt.exists_lipschitzOnWith (x := y)
  exact ⟨K,T,mem_nhdsWithin_of_mem_nhds hT,he⟩

lemma Extends.segment (hw : Extends Ω w) (p : E) (R : ℝ) (hR : 0 < R) :
    ∃ δ : ℝ → E, δ 0 = p ∧ ∀ t ∈ Ioo (-R) R, HasDerivAt δ (w (δ t)) t := by
  let t₀ : Icc (-R) R := ⟨0,by exact ⟨by linarith,hR.le⟩⟩
  let B : ℝ≥0 := ⟨R,hR.le⟩
  obtain ⟨K,hK⟩ := hw.lip (isCompact_closedBall p R)
  have h : IsPicardLindelof (fun _ => w) t₀ p B 0 1 K := by
    refine ⟨fun _ _ => hK,fun _ _ => continuousOn_const,fun _ _ y _ => ?_,?_⟩
    · simpa only [NNReal.coe_one] using hw.bound y
    · simp [B,t₀]; exact le_rfl
  obtain ⟨δ,h₁,h₂⟩ := h.exists_eq_forall_mem_Icc_hasDerivWithinAt₀
  exact ⟨δ,h₁,fun t ht => (h₂ t (Ioo_subset_Icc_self ht)).hasDerivAt
    (Icc_mem_nhds ht.1 ht.2)⟩

lemma Extends.wall_segment (hw : Extends Ω w) (hp : p ∈ Ω.boundary) {R : ℝ} (hR : 0 < R)
    (h₁ : γ 0 = p) (h₂ : ∀ t ∈ Ioo (-R) R, HasDerivAt γ (w (γ t)) t) :
    ∀ t ∈ Ioo (-R) R, γ t ∈ Ω.boundary := by
  have hz (t) (ht : t ∈ Ioo (-R) R) : HasDerivAt (Ω.ρ ∘ γ) 0 t := by
    have h := (Ω.differentiable _).hasFDerivAt.comp_hasDerivAt t (h₂ t ht)
    rw [hw.orth] at h
    exact h
  intro t ht
  have he := (convex_Ioo (-R) R).is_const_of_fderivWithin_eq_zero
    (f := Ω.ρ ∘ γ) (fun s hs => (hz s hs).differentiableAt.differentiableWithinAt)
    (fun s hs => by
      rw [fderivWithin_of_mem_nhds (isOpen_Ioo.mem_nhds hs),(hz s hs).hasFDerivAt.fderiv]
      simp) ht (show (0:ℝ) ∈ Ioo (-R) R from ⟨by linarith,hR⟩)
  simp only [Function.comp_apply,h₁] at he
  exact he.trans hp


end Szego.Geometry.Para.Plane.Flow
