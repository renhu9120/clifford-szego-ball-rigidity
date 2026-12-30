import SzegoDomain.BoundedPole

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

variable {U : Space (n+1) → Space (n+1)}

def incoming (L : Lift (target n) P U) (s : Side) (f : W → Cl n) :=
  transport s (L.input s f)
def outgoing (L : Lift (target n) P U) (f : W → Cl n) := out (L.output f)

lemma incoming_ae (hn : 0 < n) (s : Side) {φ ψ : W → Cl n}
    (he : φ =ᶠ[MeasureTheory.ae (target n).surfaceMeasure] ψ) :
    transport s φ =ᶠ[MeasureTheory.ae volume] transport s ψ := by
  filter_upwards [cayley_ae hn he] with z hz
  change φ (chart z) = ψ (chart z) at hz
  cases s <;> simp only [transport,hz]

lemma incoming_iso (hn : 0 < n) (L : Lift (target n) P U) (s : Side)
    {φ ψ : W → Cl n} (hφ : MemLp φ 2 P.surfaceMeasure) (hψ : MemLp ψ 2 P.surfaceMeasure) :
    (∫ z, coefficientPair (incoming L s φ z) (incoming L s ψ z)) =
      ∫ y, coefficientPair (φ y) (ψ y) ∂P.surfaceMeasure :=
  (isometry hn s _ _).trans (L.iso s hφ hψ)

lemma incoming_onto (hn : 0 < n) (L : Lift (target n) P U) (s : Side)
    {g : (Fin n → ℝ) → Cl n} (hg : MemLp g 2) :
    ∃ φ, MemLp φ 2 P.surfaceMeasure ∧ incoming L s φ =ᶠ[MeasureTheory.ae volume] g := by
  obtain ⟨f,hf,rfl⟩ := transport_onto hn s hg
  obtain ⟨φ,hφ,he⟩ := L.onto s hf
  exact ⟨φ,hφ,incoming_ae hn s he⟩

lemma incoming_hardy_onto (hn : 0 < n) (hr : 1 < r) (L : Lift (target n) P U)
    {s : Side} {g : (Fin n → ℝ) → Cl n} (hg : MemLp g 2) (h : Trace s r f g) :
    ∃ φ, traceClass s P φ ∧ incoming L s φ =ᶠ[MeasureTheory.ae volume] g := by
  obtain ⟨ψ,⟨hm,v,hv⟩,rfl⟩ := hardy_onto hn hr hg h
  have hd : 2 ≤ n+1 := by omega
  have ht := hardy_trace_all hd (u := ((encode n).comp_memLp' hm).toLp _)
    ((encode n).comp_memLp' hm).coeFn_toLp.symm hv hr
  obtain ⟨φ,F,hφ,hF,he⟩ := L.hardy_onto hd hr hm ht
  exact ⟨φ,⟨hφ,F,hF.to_pair hr⟩,incoming_ae hn s he⟩

theorem incoming_normal (L : Lift (target n) P U) (φ : W → Cl n) (z : Z) :
    -incoming L .left φ z = outgoing L (timesNormal P φ) z ∧
    -barMap n (incoming L .left φ z) = incoming L .right (switchSide P φ) z := by
  obtain ⟨h₁,h₂⟩ := L.intertwine φ
  obtain ⟨h₃,h₄⟩ := normal_operators (L.input .left φ) z
  exact ⟨h₃.trans (congrArg (barMap n (-mult z) * ·) (h₁ (chart_wall z))),
    h₄.trans (congrArg (· * -mult z) (h₂ (chart_wall z)))⟩

theorem half_covariance (hn : 0 < n) (hr : 1 < r) (h : Mobius F)
    (he : ∀ x ∈ upper n, F (some x) = some (T x)) (hi : T '' upper n = P.inner) :
    ∃ (U : W → W) (L : Lift (target n) P U),
      (∀ x ∈ closedUpper n, F (some x) = some (U (cayley x))) ∧
      (∀ s φ ψ g, HardyProjection s P r φ ψ g →
        Projection s r (incoming L s φ) (incoming L s ψ) (field s (L.input s g))) ∧
      (∀ φ z, -incoming L .left φ z = outgoing L (timesNormal P φ) z ∧
        -barMap n (incoming L .left φ z) = incoming L .right (switchSide P φ) z) := by
  obtain ⟨U,hU,⟨L⟩⟩ := lift_half h he hi
  exact ⟨U,L,hU,fun _ _ _ _ hp => to_projection hn hr (L.projection (by omega) hr hp),
    incoming_normal L⟩


end Half
end Covariance
end Para
end Szego.Geometry
