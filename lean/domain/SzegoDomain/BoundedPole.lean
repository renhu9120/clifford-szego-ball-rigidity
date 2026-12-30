import SzegoDomain.HalfProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

variable {T : Space (n+1) → Space (n+1)}

variable {o : Space (n+1)} {t : ℝ} {R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)}

variable {F G : Option (Space (n+1)) → Option (Space (n+1))}

namespace Half
local notation "Z" => Fin n → ℝ
variable {r : ℝ}

theorem pole_excluded {p : W} (ht : 0 < t)
    (he : ∀ x ∈ D.inner, x ≠ p ∧ polar p o t R x ∈ P.inner) : p ∉ closure D.inner := by
  obtain ⟨K,hK⟩ := P.isCompact_closure_inner.exists_bound_of_continuousOn
    (f := fun y => y-o) (continuous_id.sub continuous_const).continuousOn
  have hh : closure D.inner ⊆ {x | t ≤ K * ‖-p + x‖} := by
    apply closure_minimal _ (isClosed_le continuous_const
      (continuous_const.mul (continuous_const.add continuous_id).norm))
    intro y hy
    obtain ⟨hn,hi⟩ := he y hy
    have hv := hK _ (subset_closure hi)
    have hz : -p + y ≠ 0 := by rw [add_comm (-p),← sub_eq_add_neg];exact sub_ne_zero.mpr hn
    simp only [polar,Function.comp_apply,shift_apply,similarity,add_sub_cancel_left,
      norm_smul,Real.norm_of_nonneg ht.le,LinearIsometryEquiv.norm_map,inversion_length hz] at hv
    rw [← div_eq_mul_inv,div_le_iff₀ (norm_pos_iff.mpr hz)] at hv
    exact hv
  intro hp
  have hu : t ≤ K * ‖-p+p‖ := hh hp
  simp only [neg_add_cancel,norm_zero,mul_zero] at hu
  exact ht.not_ge hu

theorem auto_lift (h : Mobius F)
    (he : ∀ x ∈ D.inner, F (some x) = some (T x)) (hi : T '' D.inner = P.inner) :
    ∃ U : W → W, realizes F D U ∧ Nonempty (Lift D P U) := by
  have hh : ∃ U : W → W, realizes F D U := by
    rcases h.normalForm with ⟨o,t,R,_,rfl⟩|⟨p,o,t,R,ht,hz,hs⟩
    · exact ⟨_,fun _ _ => rfl⟩
    · have hn : p ∉ closure D.inner := by
        apply pole_excluded (P := P) (R := R) (o := o) ht
        intro y hy
        have hw : y ≠ p := fun e => Option.some_ne_none _ ((he p (e ▸ hy)).symm.trans hz)
        have hu : T y = polar p o t R y := Option.some.inj ((he y hy).symm.trans (hs y hw))
        exact ⟨hw,hi ▸ (show polar p o t R y ∈ T '' D.inner from ⟨y,hy,hu⟩)⟩
      exact ⟨polar p o t R,fun y hy => hs y (fun e => hn (e ▸ hy))⟩
  obtain ⟨U,hU⟩ := hh
  have eq : EqOn U T D.inner := fun x hx =>
    Option.some.inj ((hU x (subset_closure hx)).symm.trans (he x hx))
  exact h.lift hU (eq.image_eq.trans hi)

def backExt (n : ℕ) := Option.map (shiftBy (-north n)) ∘ invertExt

lemma back_mobius : Mobius (backExt n) :=
  .comp (.sim _ _ one_pos (LinearIsometryEquiv.refl ℝ W)) .inv

lemma back_eval (hx : x ≠ 0) : backExt n (some x) = some (fromBall x) := by
  simp only [backExt,Function.comp_apply,invertExt,ite_eq_right hx,Option.map_some,shift_apply,
    fromBall,sub_eq_add_neg,add_comm (-north n)]

lemma back_image : fromBall '' (target n).inner = upper n :=
  Subset.antisymm (image_subset_iff.mpr fun _ hx => back_into hx)
    (fun y hy => ⟨_,cayley_into hy,cayley_back y⟩)

theorem lift_half (h : Mobius F)
    (he : ∀ x ∈ upper n, F (some x) = some (T x)) (hi : T '' upper n = P.inner) :
    ∃ U : W → W, (∀ x ∈ closedUpper n, F (some x) = some (U (cayley x))) ∧
      Nonempty (Lift (target n) P U) := by
  have hv : T ∘ fromBall '' (target n).inner = P.inner := by rw [image_comp,back_image,hi]
  obtain ⟨U,hU,L⟩ := auto_lift (h.comp back_mobius) (T := T ∘ fromBall) (D := target n)
    (fun x hx => by rw [Function.comp_apply,back_eval (target_ne hx)];exact he _ (back_into hx)) hv
  refine ⟨U,fun x hx => ?_,L⟩
  have hn : cayley x ≠ 0 := norm_pos_iff.mp ((size_eq hx).symm ▸ size_pos hx)
  have hh := hU _ (cayley_closed hx)
  rwa [Function.comp_apply,back_eval hn,cayley_back] at hh


end Half
end Covariance
end Para
end Szego.Geometry
