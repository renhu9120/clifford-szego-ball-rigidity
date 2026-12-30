import SzegoDomain.ComponentFluxJump

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


variable {s t : ℝ}

lemma on_ray {t : ℝ} (ht : 1 < t) (_hp : 0 < ‖p-a‖) (hy : ‖y-a‖ ≤ ‖p-a‖) :
    (t-1)*‖p-a‖ ≤ ‖ray a p t-y‖ := by
  have h := norm_sub_le_norm_sub_add_norm_sub (ray a p t) y a
  rw [ray_norm _ _ (by linarith)] at h
  linarith

lemma Piece.ray_avoids (_h : Piece D C) (ht : 1 < t) (hp : 0 < ‖p-a‖)
    (hm : ∀ y ∈ C, ‖y-a‖ ≤ ‖p-a‖) : ray a p t ∉ C := by
  intro hy
  have hh := on_ray ht hp (hm _ hy)
  rw [sub_self,norm_zero] at hh
  exact (mul_pos (sub_pos.mpr ht) hp).not_ge hh

lemma Piece.ray_constant (h : Piece D C) (hs : 1 < s) (ht : 1 < t) (hp : 0 < ‖p-a‖)
    (hm : ∀ y ∈ C, ‖y-a‖ ≤ ‖p-a‖) : value D C (ray a p s) = value D C (ray a p t) := by
  let F := value D C ∘ ray a p
  have he (u : ℝ) (hu : u ∈ Ioi (1:ℝ)) : HasFDerivAt F (0 : ℝ →L[ℝ] ℝ) u := by
    have h₁ := h.deriv (h.ray_avoids hu hp hm)
    have h₂ : DifferentiableAt ℝ (ray a p) u :=
      by unfold ray; fun_prop
    have h₃ := h₁.differentiableAt.hasFDerivAt.comp u h₂.hasFDerivAt
    rw [h.zero_deriv (h.ray_avoids hu hp hm),ContinuousLinearMap.zero_comp] at h₃
    exact h₃
  exact isOpen_Ioi.is_const_of_fderiv_eq_zero isPreconnected_Ioi
    (fun u hu => (he u hu).differentiableAt.differentiableWithinAt)
    (fun u hu => (he u hu).fderiv) hs ht

lemma Piece.ray_bound (h : Piece D C) (ht : 1 < t) (hp : 0 < ‖p-a‖)
    (hm : ∀ y ∈ C, ‖y-a‖ ≤ ‖p-a‖) :
    ‖value D C (ray a p t)‖ ≤ (1/((t-1)*‖p-a‖))*D.surfaceMeasure.real C := by
  refine norm_setIntegral_le_of_norm_le_const (by finiteness) ?_
  intro y hy
  have hv := on_ray ht hp (hm y hy)
  have hr := mul_pos (sub_pos.mpr ht) hp
  have hh := hr.trans_le hv
  rw [flux,Real.norm_eq_abs,abs_div,abs_of_nonneg (sq_nonneg ‖ray a p t-y‖)]
  refine (div_le_div_of_nonneg_right (abs_real_inner_le_norm _ _) (sq_nonneg _)).trans ?_
  rw [D.norm_normal_of_mem_boundary (h.sub hy),one_mul]
  refine le_trans ?_ (one_div_le_one_div_of_le hr hv)
  apply le_of_eq; field_simp

theorem Piece.ray_zero (h : Piece D C) (ht : 1 < t) (hp : 0 < ‖p-a‖)
    (hm : ∀ y ∈ C, ‖y-a‖ ≤ ‖p-a‖) : value D C (ray a p t) = 0 := by
  by_contra he
  let L := ‖value D C (ray a p t)‖
  have hL : 0 < L := norm_pos_iff.mpr he
  let M := D.surfaceMeasure.real C
  have hM : 0 ≤ M := measureReal_nonneg
  let r := (M+1)/(L*‖p-a‖)
  have hr : 0 < r := by unfold r; positivity
  have hs : 1 < 1 + r := by linarith
  have hu := h.ray_bound hs hp hm
  rw [h.ray_constant hs ht hp hm,add_sub_cancel_left,one_div,inv_mul_eq_div] at hu
  have hv := (le_div_iff₀ (mul_pos hr hp)).mp hu
  have hw : L * (r * ‖p-a‖) = M+1 := by unfold r; field_simp
  exact (lt_add_one M).not_ge (hw.symm.trans_le hv)


end Szego.Geometry.ComponentFlux
