import SzegoDomain.CollarExclusion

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

open Pole

lemma kernel_inverse_eq (ha : a ∈ D.inner) {x : W} (hx : x ∈ D.inner)
    (hu : IsUnit (kernel D ha x)) :
    encode n ∘ (Ring.inverse ∘ kernel D ha) =ᶠ[𝓝 x] Ring.inverse ∘ szegoKernel D ha := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hc : ContinuousAt (kernel D ha) x :=
    (decode n).continuous.continuousAt.comp (szego_analytic D ha x hx).continuousAt
  have hv : ∀ᶠ y in 𝓝 x, IsUnit (kernel D ha y) :=
    hc.eventually (Units.isOpen.mem_nhds hu)
  filter_upwards [D.isOpen_inner.mem_nhds hx,hv] with y hy hi
  simp only [Function.comp_apply,encode_inverse hi,encode_kernel D ha hy]

theorem collar_exclusion (D : SmoothDomain (n+1)) (hn : 1 < n) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ (a : W) (ha : a ∈ D.inner), infDist a D.boundary < δ →
      IsUnit (kernel D ha a) ∧ ¬solvesLaplace (Ring.inverse ∘ kernel D ha) a ∧
      ∀ side : Side, ¬∀ᶠ x in 𝓝 a, equation side (Ring.inverse ∘ kernel D ha) x := by
  obtain ⟨δ,hδ,h⟩ := collar_obstruction D (by omega)
  refine ⟨δ,hδ,fun x hx he => ?_⟩
  obtain ⟨p,hp⟩ := nearest D (Nat.succ_pos _) hx
  have ht : ‖x-p‖ ≤ infDist x D.boundary := by
    apply (le_infDist ⟨p,hp.2.1⟩).mpr
    intro y hy
    rw [dist_eq_norm];exact hp.2.2 y hy
  have ho := h x hx p hp (ht.trans_lt he)
  have hu : IsUnit (kernel D hx x) := by
    rw [← encode_unit_iff,encode_kernel D hx hx]
    exact ho.1
  have hf := (szego_interior D (Nat.succ_pos _) hx hx).1.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  have hh : solvesLaplace (szegoKernel D hx) x :=
    ⟨hf,harmonic_of_left D.isOpen_inner (axes_frame _)
      (fun _ hy => (szego_interior D (Nat.succ_pos _) hx hy).2) hx hf⟩
  have hz : ¬ solvesLaplace (Ring.inverse ∘ kernel D hx) x :=
    fun h => ho.lap_ne hh ((solves_transfer (kernel_inverse_eq hx hx hu)).mp h).2
  exact ⟨hu,hz,fun side e => hz (equation_harmonic side (inverse_c2 hx hx hu) e)⟩

theorem excluded_pole (D : SmoothDomain (n+1)) (hn : 1 < n) :
    ∃ (x : W) (hx : x ∈ D.inner), IsUnit (kernel D hx x) ∧
      ¬solvesLaplace (Ring.inverse ∘ kernel D hx) x ∧
      ∀ side : Side, ¬∀ᶠ y in 𝓝 x, equation side (Ring.inverse ∘ kernel D hx) y := by
  obtain ⟨δ,hδ,h⟩ := collar_exclusion D hn
  obtain ⟨p,hp⟩ := D.boundary_nonempty (Nat.succ_pos _)
  obtain ⟨r,hr,hs⟩ := D.exists_normal_offset
  obtain ⟨t,ht,ht'⟩ := exists_between (lt_min hδ hr)
  have hx := (hs p hp t ht (ht'.le.trans (min_le_right _ _))).1
  refine ⟨_,hx,h _ hx ((infDist_le_dist_of_mem hp).trans_lt ?_)⟩
  rw [dist_eq_norm,show p-t • D.normal p-p = -(t • D.normal p) by abel,
    norm_neg,norm_smul,Real.norm_of_nonneg ht.le,D.norm_normal_of_mem_boundary hp,mul_one]
  exact ht'.trans_le (min_le_left _ _)

theorem ball_local_inverse (hn : 1 < n) {o : W} {R : ℝ} (hr : 0 < R)
    (he : D.inner = ball o R) (ha : a ∈ D.inner) :
    (∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, IsUnit (kernel D ha x) ∧
      solvesLaplace (Ring.inverse ∘ kernel D ha) x) ↔ a = o := by
  constructor
  · rintro ⟨p,hp,hh⟩
    refine (ball_pole_iff D (by omega) ha hr he).mp ⟨p,hp,?_⟩
    filter_upwards [D.isOpen_inner.mem_nhds hp,hh] with y hy hv
    exact ((solves_transfer (kernel_inverse_eq ha hy hv.1)).mp hv.2).2
  · intro h
    subst o
    obtain ⟨_,hu,hh,_⟩ := centre_interior D (by omega) ha hr he
    exact ⟨a,ha,eventually_of_mem (D.isOpen_inner.mem_nhds ha) fun y hy => ⟨hu y hy,hh y hy⟩⟩

end Para
end Szego.Geometry
