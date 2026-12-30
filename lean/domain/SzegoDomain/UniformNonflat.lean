import SzegoDomain.JetSmallness

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {U : Set (Space d)} {f : Space d → ℝ} {c : Space d} {R : ℝ}

def HasJet (U : Set V) (f : V → ℝ) (x : V) : Prop :=
  ∃ k : ℕ, iteratedFDerivWithin ℝ k f U x ≠ 0

def Sample (U : Set V) (f : V → ℝ) (S : Set V) : Prop :=
  ∃ (m : ℕ) (R : ℝ), 0 < R ∧ ∀ x ∈ S, ∀ r : ℝ, 0 < r → r ≤ R → r ≤ 1 → ball x r ⊆ U →
    ∃ z ∈ ball x r, r^m ≤ |f z|

lemma local_sample (hc : IsCompact U) (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    {p : V} (hp : p ∈ U) (hj : HasJet U f p) :
    ∃ S ∈ 𝓝[U] p, Sample U f S := by
  obtain ⟨k,hk⟩ := hj
  have hex : ∃ v : Fin k → V, partialValue U f v p ≠ 0 := by
    by_contra! hz
    apply hk
    ext v
    exact hz v
  obtain ⟨v,hv⟩ := hex
  let A := |partialValue U f v p|
  have hA : 0 < A := abs_pos.mpr hv
  obtain ⟨C,hC,h⟩ := small_jet hc hu hf v 1 one_pos (A := 1) one_pos
  have hh := ((partial_smooth hu hf v).continuousOn p hp).abs.tendsto.eventually
    (lt_mem_nhds (half_lt_self hA))
  refine ⟨{x | A/2 < |partialValue U f v x|},hh,2^k,A/2/C,by positivity,?_⟩
  intro x hx r hr ht hr' hm
  by_contra! he
  have hsmall := h x r hr hr' hm (fun z hz => by simpa using (he z hz).le)
  rw [pow_one] at hsmall
  exact not_lt.mpr (hsmall.trans ((le_div_iff₀' hC).mp ht)) hx

lemma uniform_sample (hc : IsCompact U) (hu : UniqueDiffOn ℝ U) (hf : ContDiffOn ℝ ∞ f U)
    (hj : ∀ p ∈ U, HasJet U f p) : Sample U f U := by
  apply hc.induction_on (p := Sample U f)
  · exact ⟨0,1,one_pos,fun _ hx => False.elim hx⟩
  · rintro S T hst ⟨m,R,hR,h⟩
    exact ⟨m,R,hR,fun x hx => h x (hst hx)⟩
  · rintro S T ⟨m,R,hR,h⟩ ⟨n,B,hB,g⟩
    refine ⟨max m n,min R B,lt_min hR hB,?_⟩
    intro x hx r hr ht hr' hm
    rcases hx with hx|hx
    · obtain ⟨z,hz,he⟩ := h x hx r hr (le_min_iff.mp ht).1 hr' hm
      exact ⟨z,hz,(pow_le_pow_of_le_one hr.le hr' (le_max_left m n)).trans he⟩
    · obtain ⟨z,hz,he⟩ := g x hx r hr (le_min_iff.mp ht).2 hr' hm
      exact ⟨z,hz,(pow_le_pow_of_le_one hr.le hr' (le_max_right m n)).trans he⟩
  · exact fun x hx => local_sample hc hu hf hx (hj _ hx)

lemma jet_of_value {x : V} (hx : f x ≠ 0) : HasJet U f x := by
  refine ⟨0,fun h => hx ?_⟩
  rw [← iteratedFDerivWithin_zero_apply (𝕜 := ℝ) (s := U)
    (f := f) (x := x) (fun _ => (0:V)),h]
  rfl

end KS
end Szego.Geometry
