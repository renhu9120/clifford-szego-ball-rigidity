import SzegoDomain.PerturbedPole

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

open NT Pole
variable {ha : a ∈ D.inner} {x : Space (n+1)}

def rightKernel (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  decode n ∘ garabedian D 0 ha

lemma fundamental_even (a x : W) : fundamental (n+1) 0 a x ∈ evenAlg (n+1) := by
  rw [fundamental,cauchy,smul_mul_assoc,← coords_axis (0 : Fin (n+1))]
  exact (evenAlg _).smul_mem ((evenAlg _).smul_mem (even_product _ _) _) _

lemma fundamentalLp_even (ha : a ∈ D.inner) :
    ∀ᵐ y ∂D.surfaceMeasure, fundamentalLp D 0 ha y ∈ evenAlg (n+1) := by
  filter_upwards [fundamental_ae D 0 ha] with y hy
  rw [hy]
  exact fundamental_even a y

lemma rightKernel_encode (ha : a ∈ D.inner) (hx : x ∈ D.inner) :
    encode n (rightKernel D ha x) = garabedian D 0 ha x :=
  encode_of_mem ((evenAlg _).sub_mem (fundamental_even a x)
    (right_field_even D 0 (fundamentalLp_even ha) hx))

theorem regular_projection (hd : 2 ≤ n+1) (ha : a ∈ D.inner) {r : ℝ} (hr : 1 < r) :
    HardyProjection .right D r (decode n ∘ fundamental (n+1) 0 a)
      (decode n ∘ regularRightTrace D 0 ha)
      (decode n ∘ rightField D 0 (regularRightTrace D 0 ha)) := by
  have he : encode n ∘ (decode n ∘ fundamental (n+1) 0 a) =ᶠ[ae D.surfaceMeasure]
      fundamentalLp D 0 ha := (fundamental_ae D 0 ha).mono fun y hy =>
        (encode_of_mem (fundamental_even a y)).trans hy.symm
  exact projection_realized .right hd hr he

lemma rightKernel_regular (ha : a ∈ D.inner) (hx : x ∈ D.inner) (hn : x ≠ a) :
    ContDiffAt ℝ ∞ (rightKernel D ha) x :=
  (decode n).contDiff.contDiffAt.comp x (garabedian_smooth D 0 ha hx hn)

lemma rightKernel_inverse_regular (ha : a ∈ D.inner) (hx : x ∈ D.inner) (hn : x ≠ a)
    (hu : IsUnit (rightKernel D ha x)) :
    ContDiffAt ℝ 2 (Ring.inverse ∘ rightKernel D ha) x := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hs := contDiffAt_ringInverse ℝ (n := 2) hu.unit
  rw [hu.unit_spec] at hs
  exact hs.comp x ((rightKernel_regular ha hx hn).of_le (by simp))

theorem right_inverse_obstruction (hn : 1 < n) (ha : a ∈ D.inner) :
    ∀ᶠ x in 𝓝[≠] a, x ∈ D.inner ∧ IsUnit (rightKernel D ha x) ∧
      ¬ solvesLaplace (Ring.inverse ∘ rightKernel D ha) x := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  filter_upwards [garabedian_obstructed D (by omega) 0 ha,self_mem_nhdsWithin,
    mem_nhdsWithin_of_mem_nhds (D.isOpen_inner.mem_nhds ha)] with y he hy hx
  have hu : IsUnit (rightKernel D ha y) :=
    (encode_unit_iff _).mp (by rw [rightKernel_encode ha hx];exact he.1)
  refine ⟨hx,hu,fun h => ?_⟩
  have hv : ∀ᶠ z in 𝓝 y, IsUnit (rightKernel D ha z) :=
    (rightKernel_regular ha hx hy).continuousAt.eventually (Units.isOpen.mem_nhds hu)
  have eq : encode n ∘ (Ring.inverse ∘ rightKernel D ha) =ᶠ[𝓝 y]
      Ring.inverse ∘ garabedian D 0 ha := by
    filter_upwards [hv,D.isOpen_inner.mem_nhds hx] with z hz hi
    simp only [Function.comp_apply,encode_inverse hz,rightKernel_encode ha hi]
  exact he.lap_ne (garabedian_lap D 0 ha hx hy) ((solves_transfer eq).mp h).2

end Para
end Szego.Geometry
