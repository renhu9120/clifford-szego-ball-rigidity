import SzegoDomain.BellProfilePower

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

lemma flattened_segment (hx : x ∈ Ω.boundary)
    (hs : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hz : H x = 0) (hd : fderivWithin ℝ H (closure Ω.inner) x = 0) :
    ∃ K : ℝ, 0 < K ∧ ∀ᶠ y in 𝓝[closure Ω.inner] x, ‖H y‖ ≤ K * ‖y-x‖^2 := by
  obtain ⟨F,G,L,_,hF,hG,hl,hr,hρ,_,_⟩ := flatten_chart Ω hx
  have he : G (F x) = x := hl.self_of_nhds
  obtain ⟨r,hr',hK⟩ := Metric.mem_nhds_iff.mp (hr.and
    ((hG.of_le (by simp : (1:ℕ∞ω) ≤ ∞)).eventually (by simp)))
  let U := ball (F x) r ∩ {z | L z ≤ L x}
  have hu : F x ∈ U := by
    have hh := hρ x
    rw [map_sub,show Ω.ρ x = 0 from hx,sub_eq_zero] at hh
    exact ⟨mem_ball_self hr',hh.le⟩
  have hconv : Convex ℝ U :=
    (convex_ball _ _).inter (convex_halfSpace_le L.toLinearMap.isLinear _)
  have hg : MapsTo G U (closure Ω.inner) := by
    intro z hz
    rw [Ω.closure_inner]
    change Ω.ρ (G z) ≤ 0
    rw [← hρ,(hK hz.1).1,map_sub,sub_nonpos]
    exact hz.2
  let A := fderivWithin ℝ H (closure Ω.inner)
  let B (z : E) := (A (G z)).comp (fderiv ℝ G z)
  have hd' (z) (hz : z ∈ U) : HasFDerivWithinAt (H ∘ G) (B z) U z := by
    have ht := ((hK hz.1).2.differentiableAt one_ne_zero).hasFDerivAt
    exact ((hs.differentiableOn (by simp) _ (hg hz)).hasFDerivWithinAt).comp z
      ht.hasFDerivWithinAt hg
  have hA : DifferentiableWithinAt ℝ A (closure Ω.inner) (G (F x)) :=
    (hs.fderivWithin (unique_closure Ω) (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableOn
      one_ne_zero _ (hg hu)
  have hB : DifferentiableWithinAt ℝ B U (F x) :=
    (hA.comp (F x) ((hG.differentiableAt (by simp)).differentiableWithinAt) hg).clm_comp
      (((hG.fderiv_right (by simp : (1:ℕ∞ω)+1 ≤ ∞)).differentiableAt
        one_ne_zero).differentiableWithinAt)
  obtain ⟨C,hC,hc⟩ := quadratic_convex hconv hu hd' hB
    (by rw [Function.comp_apply,he,hz]) (by simp [B,A,he,hd])
  have hmap : Tendsto F (𝓝[closure Ω.inner] x) (𝓝[U] F x) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨hF.continuous.continuousWithinAt,?_⟩
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (hF.continuous.continuousAt.eventually (ball_mem_nhds (F x) hr'))] with y hy hb
    refine ⟨hb,?_⟩
    rw [Ω.closure_inner] at hy
    change Ω.ρ y ≤ 0 at hy
    rw [← hρ,map_sub,sub_nonpos] at hy
    exact hy
  obtain ⟨K,hK,hv⟩ := (hF.differentiable (by simp) x).isBigO_sub.exists_pos
  refine ⟨C*K^2,by positivity,?_⟩
  filter_upwards [hmap.eventually hc,mem_nhdsWithin_of_mem_nhds hl,
    mem_nhdsWithin_of_mem_nhds hv.bound] with y hy h1 h2
  rw [Function.comp_apply,h1] at hy
  rw [mul_assoc,← mul_pow]
  exact hy.trans (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) h2 _) hC.le)

theorem growth_two (hx : x ∈ Ω.boundary)
    (hs : ContDiffOn ℝ ∞ H (closure Ω.inner))
    (hz : H x = 0) (hd : fderivWithin ℝ H (closure Ω.inner) x = 0) :
    ∃ C : ℝ, 0 < C ∧ ∀ y ∈ closure Ω.inner, ‖H y‖^2 ≤ C * ‖y-x‖^4 := by
  obtain ⟨K,hK,h⟩ := flattened_segment hx hs hz hd
  obtain ⟨B,hB,hb⟩ := compact_power Ω.isCompact_closure_inner hs.continuousOn hK h
  refine ⟨B^2,by positivity,fun y hy => ?_⟩
  simpa only [mul_pow,← pow_mul] using pow_le_pow_left₀ (norm_nonneg _) (hb y hy) 2


end Szego.Geometry.Para.Plane
