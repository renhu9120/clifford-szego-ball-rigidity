import SzegoDomain.MobiusNormalForm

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

lemma shift_image (D : SmoothDomain (n+1)) (p : W) :
    shiftBy (-p) '' D.inner =
      (preDomain D p 1 one_pos (LinearIsometryEquiv.refl ℝ W)).inner := by
  ext y
  change (∃ x ∈ D.inner, shiftBy (-p) x = y) ↔ shiftBy p y ∈ D.inner
  constructor
  · rintro ⟨x,hx,rfl⟩
    rwa [shift_apply,shift_apply,add_neg_cancel_left]
  · exact fun hy => ⟨_,hy,by rw [shift_apply,shift_apply,neg_add_cancel_left]⟩

theorem lift_polar {p : W} (hp : p ∉ closure D.inner) (ht : 0 < t)
    (hi : polar p o t R '' D.inner = P.inner) : Nonempty (Lift D P (polar p o t R)) := by
  let A := preDomain D p 1 one_pos (LinearIsometryEquiv.refl ℝ W)
  let B := preDomain P o t ht R
  have ha : shiftBy (-p) '' D.inner = A.inner := shift_image D p
  have hb : similarity o t R '' B.inner = P.inner := pre_image P o ht R
  have hz : 0 ∉ closure A.inner := by
    intro hz
    have hs : shiftBy p '' closure A.inner ⊆ closure (shiftBy p '' A.inner) :=
      image_closure_subset_closure_image (sim_smooth _ _ _).continuous
    have hw : shiftBy p '' A.inner = D.inner := pre_image D p one_pos _
    rw [hw] at hs
    exact hp (hs ⟨0,hz,by simp [shift_apply]⟩)
  have he : inversion '' A.inner = B.inner := by
    apply (simHomeo o t ht R).injective.image_injective
    change similarity o t R '' (inversion '' A.inner) = similarity o t R '' B.inner
    rw [hb,← ha,← image_comp,← image_comp]
    exact hi
  obtain ⟨a⟩ := lift_similarity one_pos ha
  obtain ⟨b⟩ := lift_inversion hz he
  obtain ⟨c⟩ := lift_similarity ht hb
  exact ⟨a.comp (b.comp c)⟩

def realizes (F : Option W → Option W) (D : SmoothDomain (n+1)) (T : W → W) :=
  ∀ x ∈ closure D.inner, F (some x) = some (T x)

theorem Mobius.lift (h : Mobius F) (hfin : realizes F D T) (hi : T '' D.inner = P.inner) :
    ∃ U : W → W, realizes F D U ∧ Nonempty (Lift D P U) := by
  have ht {U : W → W} (hu : realizes F D U) : U '' D.inner = P.inner := by
    refine Eq.trans (Set.EqOn.image_eq ?_) hi
    exact fun x hx => Option.some.inj ((hu x (subset_closure hx)).symm.trans
      (hfin x (subset_closure hx)))
  rcases h.normalForm with ⟨o,t,R,hp,rfl⟩|⟨p,o,t,R,hp,hz,hs⟩
  · have hu : realizes (Option.map (similarity o t R)) D (similarity o t R) := fun _ _ => rfl
    exact ⟨_,hu,lift_similarity hp (ht hu)⟩
  · have hn : p ∉ closure D.inner := fun h' =>
      Option.some_ne_none _ ((hfin p h').symm.trans hz)
    have hu : realizes F D (polar p o t R) := fun y hy => hs _ (fun e => hn (e ▸ hy))
    exact ⟨_,hu,lift_polar hn hp (ht hu)⟩

/-- The two projection equations, including both normal identities with
their specified output pullbacks, for any bounded smooth domain pair. -/
theorem Mobius.covariance (h : Mobius F) (hfin : realizes F D T) (hi : T '' D.inner = P.inner)
    (hd : 2 ≤ n+1) {r : ℝ} (hr : 1 < r) :
    ∃ (U : W → W) (L : Lift D P U), realizes F D U ∧
      (∀ s φ ψ g, HardyProjection s P r φ ψ g →
        HardyProjection s D r (L.input s φ) (L.input s ψ) (L.input s g)) ∧
      (∀ g, EqOn (timesNormal D (L.input .left g)) (L.output (timesNormal P g)) D.boundary ∧
        EqOn (switchSide D (L.input .left g)) (L.input .right (switchSide P g)) D.boundary) := by
  obtain ⟨U,hu,⟨L⟩⟩ := h.lift hfin hi
  exact ⟨U,L,hu,fun _ _ _ _ hp => L.projection hd hr hp,L.intertwine⟩


end Covariance
end Para
end Szego.Geometry
