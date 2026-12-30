import SzegoDomain.CayleyMeasure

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

lemma chart_inj : Function.Injective (chart (n := n)) := by
  intro z w he
  have hh := congrArg fromBall he
  rw [chart,chart,cayley_back,cayley_back] at hh
  funext i
  simpa [plane,spatial] using congrArg (fun x : W => x i.succ) hh

lemma chart_embedding : MeasurableEmbedding (chart (n := n)) :=
  chart_cont.measurableEmbedding chart_inj

lemma chart_ae_iff (hn : 0 < n) {p : W → Prop} :
    (∀ᵐ x ∂(target n).surfaceMeasure, p x) ↔ ∀ᵐ z : Fin n → ℝ, p (chart z) := by
  rw [← (cayley_measure hn).map_eq,chart_embedding.ae_map_iff]
  exact ⟨fun h => h.filter_mono plane_ac.ae_le,fun h =>
    h.filter_mono (withDensity_absolutelyContinuous _ _).ae_le⟩

def mult (z : Fin n → ℝ) := factor (plane z)

lemma mult_cont : Continuous (mult (n := n)) := continuous_iff_continuousAt.mpr fun z =>
  (factor_reg (plane_mem z)).continuousAt.comp plane_cont.continuousAt

lemma mult_norm (z : Z) : mult z * barMap n (mult z) = areaWeight z • (1 : Cl n) :=
  inv_norm (move_ne (plane_mem z))

lemma bar_mult (z : Z) : barMap n (mult z) * mult z = areaWeight z • (1 : Cl n) :=
  weight_switch (area_pos z).ne' (mult_norm z)

def transport (s : Side) (g : W → Cl n) (z : Fin n → ℝ) :=
  match s with
  | .left => mult z * g (chart z)
  | .right => g (chart z) * -mult z

def out (g : W → Cl n) (z : Fin n → ℝ) := barMap n (-mult z) * g (chart z)

lemma transport_pair (s : Side) (f g : W → Cl n) (z : Z) :
    coefficientPair (transport s f z) (transport s g z) =
    areaWeight z * coefficientPair (f (chart z)) (g (chart z)) := by
  cases s with
  | left => exact pair_left (bar_mult z) _ _
  | right => exact pair_right (u := -mult z) (by rw [map_neg,neg_mul_neg,mult_norm]) _ _

theorem isometry (hn : 0 < n) (s : Side) (f g : W → Cl n) :
    (∫ z, coefficientPair (transport s f z) (transport s g z)) =
      ∫ x, coefficientPair (f x) (g x) ∂(target n).surfaceMeasure := by
  rw [← (cayley_measure hn).map_eq,chart_embedding.integral_map,plane_integral]
  simp only [transport_pair,smul_eq_mul]

def energy (u : Cl n) := ‖flatten (n+1) (encode n u)‖^2

lemma energy_formula (u : Cl n) : energy u = (2:ℝ)^(n+1) * coefficientPair u u := by
  rw [energy,← real_inner_self_eq_norm_sq,frobenius,encode_apply,trace_pair]

lemma square_iff {α : Type} [MeasurableSpace α] {μ : Measure α} {g : α → Cl n}
    (hg : AEStronglyMeasurable g μ) : MemLp g 2 μ ↔ Integrable (energy ∘ g) μ := by
  let L := (flatten (n+1)).comp (encode n)
  let M := (decode n).comp (assemble (n+1))
  have hm : AEStronglyMeasurable (L ∘ g) μ := L.continuous.comp_aestronglyMeasurable hg
  constructor
  · intro h
    exact (memLp_two_iff_integrable_sq_norm hm).mp (L.comp_memLp' h)
  · intro h
    have he : M ∘ (L ∘ g) = g := by
      funext z
      simp only [L,M,Function.comp_apply,ContinuousLinearMap.comp_apply,assemble_flatten,decode_encode]
    rw [← he]
    exact M.comp_memLp' ((memLp_two_iff_integrable_sq_norm hm).mpr h)


end Half
end Covariance
end Para
end Szego.Geometry
