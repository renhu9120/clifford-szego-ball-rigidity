import SzegoDomain.BellFamilyBase

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

def NoBellZeros (hp : p ∈ Ω.inner) :=
  ∀ c : ℂ, ‖c‖ = 1 → ∀ x ∈ Ω.inner, x ≠ p → bellValue hp c x ≠ 0

lemma unimodular_ratio {u v : ℂ} (he : ‖u‖ = ‖v‖) :
    ∃ c : ℂ, ‖c‖ = 1 ∧ u = c*v := by
  by_cases hv : v = 0
  · rw [hv,norm_zero,norm_eq_zero] at he
    exact ⟨1,norm_one,by rw [hv,he,mul_zero]⟩
  exact ⟨u/v,by rw [norm_div,he,div_self (norm_ne_zero_iff.mpr hv)],
    (div_mul_cancel₀ _ hv).symm⟩

lemma NoBellZeros.separate (h : NoBellZeros hp) (hx : x ∈ Ω.inner) (hne : x ≠ p) :
    ‖number (closed Ω hp x)‖ ≠ ‖number (wallL hp x)‖ := by
  intro he
  obtain ⟨c,hc,hu⟩ := unimodular_ratio he
  apply h c hc x hx hne
  rw [bell_eval,← wallL_number,S,value_point,hu,sub_self]

lemma delta_ne (hne : x ≠ p) : number (delta p x) ≠ 0 := by
  rw [delta_number]
  exact sub_ne_zero.mpr (point.symm.injective.ne hne)

theorem NoBellZeros.dominates (h : NoBellZeros hp) (hc : IsPreconnected Ω.inner)
    (hx : x ∈ Ω.inner) (hne : x ≠ p) :
    ‖number (closed Ω hp x)‖ < ‖number (wallL hp x)‖ := by
  let f (y : E) := ‖number (delta p y)‖ * ‖number (closed Ω hp y)‖
  let g (y : E) := ‖number (divisor hp y)‖
  have hf : ContinuousOn f Ω.inner :=
    ((numberL.continuous.comp (delta_smooth p).continuous).norm.continuousOn).mul
      ((numberL.continuous.comp_continuousOn
        ((closed_cont Ω (by decide) hp).mono subset_closure)).norm)
  have hg : ContinuousOn g Ω.inner :=
    (numberL.continuous.comp_continuousOn
      ((divisor_smooth hp).continuousOn.mono subset_closure)).norm
  have hz : f p < g p := by
    unfold f g
    rw [delta_number,sub_self,norm_zero,zero_mul,divisor_number,den_at]
    exact norm_pos_iff.mpr residue_ne
  have he (y : E) (hy : y ≠ p) :
      g y = ‖number (delta p y)‖ * ‖number (wallL hp y)‖ := by
    unfold g
    rw [divisor_eq hp hy,map_mul,norm_mul]
  by_contra! hv
  have hw : g x ≤ f x := by
    rw [he _ hne]
    exact mul_le_mul_of_nonneg_left hv (norm_nonneg _)
  obtain ⟨y,hy,hl⟩ := hc.intermediate_value₂ hp hx hf hg hz.le hw
  have hne' : y ≠ p := by rintro rfl;exact hz.ne hl
  rw [he _ hne'] at hl
  exact h.separate hy hne' (mul_left_cancel₀ (norm_ne_zero_iff.mpr (delta_ne hne')) hl)

theorem NoBellZeros.garabedian_ne (h : NoBellZeros hp) (hc : IsPreconnected Ω.inner)
    (x : E) (hx : x ∈ Ω.inner) (hn : x ≠ p) : rightKernel Ω hp x ≠ 0 := by
  intro hz
  have he := h.dominates hc hx hn
  rw [wallL_inner hp hx,hz,map_zero,norm_zero] at he
  exact (norm_nonneg _).not_gt he


end Szego.Geometry.Para.Plane
