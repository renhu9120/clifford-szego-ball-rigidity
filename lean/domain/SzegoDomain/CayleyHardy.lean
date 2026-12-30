import SzegoDomain.CayleyReturn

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

variable {z : Fin n → ℝ} {r : ℝ}

variable {side : Side}

lemma Trace.turn (h : Trace side r f g) :
    Trace .left r (turnCl side n ∘ f) (turnCl side n ∘ g) := by
  let L := turnCl side n
  obtain ⟨u,hu,hb⟩ := h.2.1
  refine ⟨?_,⟨_,hu.const_mul ‖L‖,?_⟩,h.2.2.mono fun z hz =>
    (L.continuous.tendsto _).comp hz⟩
  · intro y hy
    obtain ⟨hc,he⟩ := h.1 y hy
    have hh : ContDiffAt ℝ 1 (turnCl side n ∘ f) y := L.contDiff.contDiffAt.comp y hc
    refine ⟨hh,(equation_iff .left (hh.differentiableAt one_ne_zero)).mpr ?_⟩
    rw [show toLeft .left n ∘ (turnCl side n ∘ f) = toLeft side n ∘ f from
      funext fun _ => turn_encode _ _]
    exact (equation_iff side (hc.differentiableAt one_ne_zero)).mp he
  · filter_upwards [hb] with z hz
    exact fun y hy => (L.le_opNorm _).trans (mul_le_mul_of_nonneg_left (hz y hy) (norm_nonneg _))

theorem from_half (hn : 0 < n) (hr : 1 < r) {φ : W → Cl n}
    (hm : MemLp φ 2 (target n).surfaceMeasure)
    (h : Trace side r f (transport side φ)) :
    traceClass side (target n) φ := by
  let w := (toLeft side n).comp_memLp' hm
  let u := w.toLp _
  have hu : (u : W → Ops (n+1)) =ᶠ[MeasureTheory.ae (target n).surfaceMeasure] toLeft side n ∘ φ :=
    w.coeFn_toLp
  suffices he : u ∈ traceSpace (target n) (coords (n+1)) from
    ⟨hm,_,from_left_pair side (target n) ⟨u,he⟩ hu⟩
  clear_value u
  clear w
  cases side with
  | left => exact from_half_left hn hr hm h hu
  | right =>
    let L := turnCl .right n
    have ht := h.turn
    have he : L ∘ transport .right φ = transport .left (-(L ∘ φ)) := by
      funext z
      simp only [L,Function.comp_apply,transport,turn_mult,Pi.neg_apply]
      rw [mul_neg]
    rw [show turnCl .right n = L from rfl,he] at ht
    apply (Submodule.neg_mem_iff _).mp
    refine from_half_left hn hr (L.comp_memLp' hm).neg ht ?_
    filter_upwards [Lp.coeFn_neg u,hu] with y hy hz
    simp only [hy,Pi.neg_apply,hz,Function.comp_apply,map_neg,L,turn_encode]

theorem hardy_iff (hn : 0 < n) (hr : 1 < r) {φ : W → Cl n} :
    traceClass side (target n) φ ↔
      MemLp (transport side φ) 2 ∧ ∃ F, Trace side r F (transport side φ) := by
  constructor
  · rintro ⟨hm,F,hF⟩
    exact ⟨(transport_iff hn side).mp hm,_,to_half hn hr hm hF⟩
  · rintro ⟨hm,F,hF⟩
    exact from_half hn hr ((transport_iff hn side).mpr hm) hF

theorem hardy_onto (hn : 0 < n) (hr : 1 < r) (hg : MemLp g 2) (h : Trace side r f g) :
    ∃ φ, traceClass side (target n) φ ∧ transport side φ = g := by
  obtain ⟨φ,hm,he⟩ := transport_onto hn side hg
  exact ⟨φ,from_half hn hr hm (he.symm ▸ h),he⟩


end Half
end Covariance
end Para
end Szego.Geometry
