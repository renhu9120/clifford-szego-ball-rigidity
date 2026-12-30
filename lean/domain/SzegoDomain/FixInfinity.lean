import SzegoDomain.ExtendedDistance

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

lemma isometric_axes (f : W → W) (hs : Function.Surjective f)
    (hz : f 0 = 0) (he : ∀ x y, ‖f x-f y‖ = ‖x-y‖) : ∃ R : W ≃ₗᵢ[ℝ] W, ∀ y, f y = R y := by
  have hn (y) : ‖f y‖ = ‖y‖ := by simpa only [hz,sub_zero] using he y 0
  have hi (x y) : ⟪f x,f y⟫ = ⟪x,y⟫ := by
    simp only [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two,he,hn]
  let A : W →ₗᵢ[ℝ] W :=
    { toFun := f
      map_add' := by
        intro x y
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hs z
        rw [inner_add_left,hi,hi,hi,inner_add_left]
      map_smul' := by
        intro t y
        apply ext_inner_right ℝ
        intro z
        obtain ⟨w,rfl⟩ := hs z
        simp only [RingHom.id_apply,real_inner_smul_left,hi]
      norm_map' := hn }
  exact ⟨A.toLinearIsometryEquiv rfl,fun y => rfl⟩

lemma as_similarity (f : W → W) (hs : Function.Surjective f)
    (ht : 0 < t) (he : ∀ x y, ‖f x-f y‖ = t * ‖x-y‖) :
    ∃ R : W ≃ₗᵢ[ℝ] W, f = similarity (f 0) t R := by
  let g (x : W) := t⁻¹ • (f x-f 0)
  have hg : Function.Surjective g := by
    intro y
    obtain ⟨x,hx⟩ := hs (t • y + f 0)
    exact ⟨x,by unfold g; rw [hx,add_sub_cancel_right,inv_smul_smul₀ ht.ne']⟩
  obtain ⟨R,hR⟩ := isometric_axes g hg (by simp [g]) (by
    intro x y
    unfold g
    rw [← smul_sub,sub_sub_sub_cancel_right,norm_smul,Real.norm_of_nonneg
      (by positivity),he,inv_mul_cancel_left₀ ht.ne'])
  refine ⟨R,?_⟩
  funext x
  rw [similarity,← hR]
  unfold g
  rw [smul_inv_smul₀ ht.ne',add_sub_cancel]

theorem Balanced.atInfinity (h : Balanced F) (hinf : F none = none) :
    ∃ (o : W) (t : ℝ) (R : W ≃ₗᵢ[ℝ] W), 0 < t ∧ F = Option.map (similarity o t R) := by
  obtain ⟨hb,k,hk,he⟩ := h
  have hfin (x : W) : ∃ y, F (some x) = some y := by
    cases hh : F (some x) with
    | none => exact False.elim (Option.some_ne_none _ (hb.1 (hh.trans hinf.symm)))
    | some y => exact ⟨y,rfl⟩
  choose f hf using hfin
  have hs : Function.Surjective f := by
    intro y
    obtain ⟨z,hz⟩ := hb.2 (some y)
    rcases z with _|x
    · simp [hinf] at hz
    exact ⟨x,Option.some.inj ((hf x).symm.trans hz)⟩
  have hc (x : W) : k (some x) = (k none)⁻¹ := by
    have hh := he (some x) none
    simp only [hf,hinf,gap,mul_one] at hh
    exact eq_inv_of_mul_eq_one_left hh.symm
  obtain ⟨R,hR⟩ := as_similarity f hs (mul_pos (inv_pos.mpr (hk none)) (inv_pos.mpr (hk none)))
    (by intro x y;simpa only [hf,hc,gap] using he (some x) (some y))
  refine ⟨f 0,_,R,mul_pos (inv_pos.mpr (hk none)) (inv_pos.mpr (hk none)),?_⟩
  funext z
  rcases z with _|x
  · exact hinf
  exact (hf x).trans (congrArg some (congrFun hR x))


end Covariance
end Para
end Szego.Geometry
