import SzegoDomain.FlatCriterion

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

theorem flat_equivalence (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    (hi : HarmonicInverse D ha) :
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (NoFlat D ha ↔ ∃ k, GrowthNear D (Ring.inverse ∘ szegoKernel D ha) k) ∧
    (NoFlat D ha ↔ centred) := by
  intro centred
  have hb : (∃ k, GrowthNear D (Ring.inverse ∘ szegoKernel D ha) k) → centred := by
    rintro ⟨k,hk⟩
    exact polynomial_column_ball D hd ha (q := 1) one_ne_zero
      (fun y hy => (hi.2 y hy).1) (fun y hy => (hi.2 y hy).2)
      (fun y hy => Ring.mul_inverse_cancel _ (hi.1 y hy)) hk
  have hn : centred → NoFlat D ha := by
    rintro ⟨r,hr,he⟩
    obtain ⟨c,hc,_,h⟩ := centre_class D hd.le ha hr he
    have hh : EqOn (closedKernel D ha) (fun _ => c • (1 : Ops d)) D.inner :=
      fun _ hx => (closed_inner D ha hx).trans (h _ hx)
    have hv := hh.of_subset_closure (closed_continuous D hd.le ha) continuousOn_const
      subset_closure (Subset.refl _)
    intro x hx
    refine jet_of_value ?_
    rw [detField,hv (wall_closure D hx),← h _ ha]
    exact det_nonzero (hi.1 a ha)
  exact ⟨⟨hi.growth hd.le,hn ∘ hb⟩,⟨hb ∘ hi.growth hd.le,hn⟩⟩

end KS
namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def OpenHarmonic (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :=
  (∀ x ∈ D.inner, IsUnit (kernel D ha x)) ∧
  (∀ x ∈ D.inner, solvesLaplace (Ring.inverse ∘ kernel D ha) x)

lemma OpenHarmonic.lift {D : SmoothDomain (n+1)} {z : W} {hz : z ∈ D.inner}
    (h : OpenHarmonic D hz) : HarmonicInverse D hz := by
  have hu (x) (hx : x ∈ D.inner) : IsUnit (szegoKernel D hz x) := by
    rw [← encode_kernel D hz hx]
    exact (encode_unit_iff _).mpr (h.1 x hx)
  exact ⟨hu,fun x hx => ⟨inverse_smooth D hz hx (hu x hx),
    lap_inverse_transfer D hz h.1 hx (h.2 x hx).2⟩⟩

theorem flat_growth (D : SmoothDomain (n+1)) (hn : 1 < n) {z : W} (hz : z ∈ D.inner)
    (h : OpenHarmonic D hz) :
    (NoFlat D hz ↔ ∃ k, GrowthNear D (Ring.inverse ∘ kernel D hz) k) ∧
    (NoFlat D hz ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball z R) := by
  obtain ⟨he,hb⟩ := flat_equivalence D (by omega) hz h.lift
  have heq (x) (hx : x ∈ D.inner) :
      encode n (Ring.inverse (kernel D hz x)) = Ring.inverse (szegoKernel D hz x) := by
    rw [encode_inverse (h.1 _ hx),encode_kernel D hz hx]
  refine ⟨he.trans ⟨?_,?_⟩,hb⟩
  · rintro ⟨k,hk⟩
    obtain ⟨r,C,hr,hC,hc⟩ := hk.linear (decode n)
    refine ⟨k,r,C,hr,hC,fun x p hx ht => ?_⟩
    have hl := hc x p hx ht
    simp only [Function.comp_apply,← heq x hx.1,decode_encode] at hl
    exact hl
  · rintro ⟨k,hk⟩
    obtain ⟨r,C,hr,hC,hc⟩ := hk.linear (encode n)
    refine ⟨k,r,C,hr,hC,fun x p hx ht => ?_⟩
    have hl := hc x p hx ht
    simp only [Function.comp_apply,heq x hx.1] at hl
    exact hl

end Para
end Szego.Geometry
