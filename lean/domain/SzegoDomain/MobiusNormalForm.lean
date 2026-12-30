import SzegoDomain.FixInfinity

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

/-- Möbius transformations are generated on the one-point extension,
so no domain condition is imposed on the intermediate factors. -/
inductive Mobius {n : ℕ} : (Option (Space (n+1)) → Option (Space (n+1))) → Prop where
  | sim (o : Space (n+1)) (t : ℝ) (ht : 0 < t)
      (R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)) : Mobius (Option.map (similarity o t R))
  | inv : Mobius invertExt
  | comp {F G : Option (Space (n+1)) → Option (Space (n+1))} : Mobius G → Mobius F → Mobius (G ∘ F)

theorem Mobius.balanced (h : Mobius F) : Balanced F := by
  induction h with
  | sim o _ ht R => exact balanced_sim o ht R
  | inv => exact balanced_inv
  | comp _ _ i j => exact i.comp j

def shiftBy (p : W) := similarity p 1 (LinearIsometryEquiv.refl ℝ W)

lemma shift_apply (p y : W) : shiftBy p y = p+y := by simp [shiftBy,similarity]

def polar (p o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W) :=
  similarity o t R ∘ inversion ∘ shiftBy (-p)

theorem Mobius.normalForm (h : Mobius F) :
    (∃ (o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W), 0 < t ∧ F = Option.map (similarity o t R)) ∨
    (∃ (p o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W), 0 < t ∧ F (some p) = none ∧
      ∀ y ≠ p, F (some y) = some (polar p o t R y)) := by
  obtain ⟨z,hz⟩ := h.balanced.1.2 none
  rcases z with _|p
  · exact Or.inl (h.balanced.atInfinity hz)
  let A := Option.map (shiftBy p) ∘ invertExt
  have ha : Balanced A :=
    (balanced_sim p one_pos (LinearIsometryEquiv.refl ℝ W)).comp balanced_inv
  have he : (F ∘ A) none = none := by simpa [A,invertExt,shift_apply] using hz
  obtain ⟨o,t,R,ht,hs⟩ := (h.balanced.comp ha).atInfinity he
  refine Or.inr ⟨p,o,t,R,ht,hz,?_⟩
  intro y hy
  have hn : shiftBy (-p) y ≠ 0 := by rw [shift_apply,add_comm (-p),← sub_eq_add_neg];exact sub_ne_zero.mpr hy
  have hh := congrFun hs (invertExt (some (shiftBy (-p) y)))
  change F (Option.map (shiftBy p) (invertExt (invertExt (some (shiftBy (-p) y))))) = _ at hh
  rw [invert_twice,Option.map_some,show shiftBy p (shiftBy (-p) y) = y by
    rw [shift_apply,shift_apply,add_neg_cancel_left]] at hh
  simpa only [polar,Function.comp_apply,invertExt,ite_eq_right hn,Option.map_some] using hh


end Covariance
end Para
end Szego.Geometry
