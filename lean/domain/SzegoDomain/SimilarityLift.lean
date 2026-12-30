import SzegoDomain.OrthogonalFactors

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

theorem spin_similarity (ht : 0 < t) (hi : similarity o t R '' D.inner = P.inner)
    (hs : Spin R) : Nonempty (Lift D P (similarity o t R)) := by
  obtain ⟨u,b,hu,hb,he⟩ := hs
  obtain ⟨h₁,h₂⟩ := sim_data ht hi
  have hw := sim_reverse ht hi
  unfold revSim at hw
  obtain ⟨h₃,h₄⟩ := sim_data (inv_pos.mpr ht) hw
  let S := similarityChart P D (-(t⁻¹ • R.symm o)) t⁻¹ (inv_pos.mpr ht) R.symm h₃ h₄
  let q := similarityWeights D P o t ht R h₁ h₂ u b hu hb he
  exact ⟨.spin (S := S) q ⟨fun y _ => rev_left ht y,fun y _ => rev_right ht y⟩⟩

theorem lift_similarity (ht : 0 < t) (hi : similarity o t R '' D.inner = P.inner) :
    Nonempty (Lift D P (similarity o t R)) := by
  rcases spin_dichotomy R with hs|hs
  · exact spin_similarity ht hi hs
  let A := (flipTime n).trans R
  let E := preDomain P o t ht A
  have he : similarity o t A ∘ flipTime n = similarity o t R := by
    funext y
    simp only [Function.comp_apply,similarity,A,LinearIsometryEquiv.trans_apply,flip_twice]
  have ha : similarity o t A '' E.inner = P.inner := pre_image P o ht A
  have hh : flipTime n '' D.inner = E.inner := by
    apply (simHomeo o t ht A).injective.image_injective
    change similarity o t A '' (flipTime n '' D.inner) = _
    rw [← image_comp,he,hi]
    exact ha.symm
  obtain ⟨L⟩ := spin_similarity ht ha hs
  rw [← he]
  exact ⟨.comp (.mirror hh) L⟩

lemma involution_wall {T : W → W} (h : Function.Involutive T)
    (hc : ContinuousOn T (closure D.inner)) (he : T '' D.inner = P.inner) :
    MapsTo T D.boundary P.boundary := by
  intro y hy
  rw [← P.frontier_inner,P.isOpen_inner.frontier_eq,← he]
  refine ⟨hc.image_closure ⟨y,wall_closure D hy,rfl⟩,?_⟩
  rintro ⟨z,hz,hzy⟩
  have hy' := (h.injective hzy) ▸ hz
  exact (show y ∉ D.inner from (show D.ρ y = 0 from hy).not_lt) hy'

lemma inversion_smooth (h : 0 ∉ closure D.inner) :
    ContinuousOn inversion (closure D.inner) := by
  intro y hy
  exact (inversion_deriv (n := n) (x := y) (fun e => h (e ▸ hy))).continuousAt.continuousWithinAt

theorem lift_inversion (h : 0 ∉ closure D.inner) (hi : inversion '' D.inner = P.inner) :
    Nonempty (Lift D P inversion) := by
  have hc := inversion_smooth h
  have h' : 0 ∉ closure P.inner := by
    have hs : closure P.inner ⊆ inversion '' closure D.inner := by
      apply closure_minimal _ (D.isCompact_closure_inner.image_of_continuousOn hc).isClosed
      rw [← hi]
      exact image_mono subset_closure
    intro hz
    obtain ⟨z,hz,he⟩ := hs hz
    have h₀ : z = 0 := by
      rw [← inversion_involution z,he]
      simp [inversion]
    exact h (h₀ ▸ hz)
  have hv : Function.Involutive (inversion (n := n)) := inversion_involution
  have hu : inversion '' P.inner = D.inner := by
    rw [← hi,image_image];simp only [inversion_involution,image_id']
  have hb : BijOn inversion D.inner P.inner := by
    rw [← hi];exact hv.injective.injOn.bijOn_image
  have hb' : BijOn inversion P.inner D.inner := by
    rw [← hu];exact hv.injective.injOn.bijOn_image
  let S := inversionChart P D h' hb' (involution_wall hv (inversion_smooth h') hu)
  exact ⟨.spin (S := S) (inversionWeights D P h hb (involution_wall hv hc hi))
    ⟨fun y _ => hv y,fun y _ => hv y⟩⟩


end Covariance
end Para
end Szego.Geometry
