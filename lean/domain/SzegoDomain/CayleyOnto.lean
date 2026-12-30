import SzegoDomain.CayleyPair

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

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

def inverseMult (z : Fin n → ℝ) := (areaWeight z)⁻¹ • barMap n (mult z)

lemma inverse_cont : Continuous (inverseMult (n := n)) :=
  (area_cont.inv₀ (fun z => (area_pos z).ne')).smul ((barMap n).continuous.comp mult_cont)

lemma inverse_left (z : Z) : inverseMult z * mult z = 1 := by
  rw [inverseMult,smul_mul_assoc,bar_mult,inv_smul_smul₀ (area_pos z).ne']

lemma inverse_right (z : Z) : mult z * inverseMult z = 1 := reverse_inverse (inverse_left z)

def reverseAt (s : Side) (g : (Fin n → ℝ) → Cl n) (z : Fin n → ℝ) :=
  match s with
  | .left => inverseMult z * g z
  | .right => g z * -inverseMult z

def restore (s : Side) (g : (Fin n → ℝ) → Cl n) :=
  Function.extend chart (reverseAt s g) (fun _ => 0)

lemma restore_chart (s : Side) (g : (Fin n → ℝ) → Cl n) (z : Z) :
    restore s g (chart z) = reverseAt s g z := chart_inj.extend_apply _ _ _

lemma transport_restore (s : Side) (g : (Fin n → ℝ) → Cl n) :
    transport s (restore s g) = g := by
  funext z
  cases s with
  | left => rw [transport,restore_chart,reverseAt,← mul_assoc,inverse_right,one_mul]
  | right => rw [transport,restore_chart,reverseAt,mul_assoc,neg_mul_neg,inverse_left,mul_one]

lemma reverse_transport (s : Side) (f : W → Cl n) :
    reverseAt s (transport s f) = f ∘ chart := by
  funext z
  cases s with
  | left => rw [reverseAt,transport,← mul_assoc,inverse_left,one_mul];rfl
  | right => rw [reverseAt,transport,mul_assoc,neg_mul_neg,inverse_right,mul_one];rfl

lemma restore_transport (hn : 0 < n) (s : Side) (f : W → Cl n) :
    restore s (transport s f) =ᶠ[MeasureTheory.ae (target n).surfaceMeasure] f := by
  apply (chart_ae_iff hn).mpr
  exact Eventually.of_forall fun z => (restore_chart s _ _).trans (congrFun (reverse_transport s f) z)

lemma meas_iff (hn : 0 < n) (s : Side) :
    AEStronglyMeasurable f (target n).surfaceMeasure ↔ AEStronglyMeasurable (transport s f) := by
  rw [← (cayley_measure hn).map_eq,chart_embedding.aestronglyMeasurable_map_iff]
  constructor
  · intro h
    have hh := h.mono_ac plane_ac
    cases s with
    | left => exact mult_cont.aestronglyMeasurable.mul hh
    | right => exact hh.mul mult_cont.neg.aestronglyMeasurable
  · intro h
    suffices ht : AEStronglyMeasurable (f ∘ chart) volume from
      ht.mono_ac (withDensity_absolutelyContinuous _ _)
    rw [← reverse_transport s]
    cases s with
    | left => exact inverse_cont.aestronglyMeasurable.mul h
    | right => exact h.mul inverse_cont.neg.aestronglyMeasurable

theorem transport_iff (hn : 0 < n) (s : Side) :
    MemLp f 2 (target n).surfaceMeasure ↔ MemLp (transport s f) 2 := by
  by_cases hm : AEStronglyMeasurable f (target n).surfaceMeasure
  · rw [square_iff hm,square_iff ((meas_iff hn s).mp hm),← (cayley_measure hn).map_eq,
      chart_embedding.integrable_map_iff,weightedPlane,
      integrable_withDensity_iff area_cont.measurable.ennreal_ofReal
        (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
    have he : (fun z => ((energy ∘ f) ∘ chart) z * (ENNReal.ofReal (areaWeight z)).toReal) =
        energy ∘ transport s f := by
      funext z
      simp only [Function.comp_apply,energy_formula,transport_pair,
        ENNReal.toReal_ofReal (area_pos _).le]
      ring
    rw [he]
  · exact iff_of_false (fun h => hm h.aestronglyMeasurable)
      (fun h => hm ((meas_iff hn s).mpr h.aestronglyMeasurable))

theorem transport_onto (hn : 0 < n) (s : Side) (hg : MemLp g 2) :
    ∃ f : W → Cl n, MemLp f 2 (target n).surfaceMeasure ∧ transport s f = g :=
  ⟨restore s g,(transport_iff hn s).mpr (by rw [transport_restore];exact hg),transport_restore s g⟩


end Half
end Covariance
end Para
end Szego.Geometry
