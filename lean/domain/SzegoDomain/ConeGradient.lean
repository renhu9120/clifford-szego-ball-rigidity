import SzegoDomain.HardyNumerators

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {f : Space d → ℝ} {r : ℝ}

lemma inside_normal (D : SmoothDomain d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ D.boundary, ball (D.parallelMap t y) t ⊆ D.inner ∧
      dist (D.parallelMap t y) y = t := by
  obtain ⟨R,s⟩ := smooth_rolling D
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)] with t ht ht'
  intro y hy
  rw [D.parallelMap_of_mem_boundary hy]
  have hp : 0 < t := ht
  have hR : t < R := ht'
  have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
  let x := y-t • D.normal y
  let b := y-R • D.normal y
  have hn := s.unit _ hy'
  have hx : dist x b = R-t := by
    rw [dist_eq_norm,show x-b = (R-t) • D.normal y by unfold x b;rw [sub_smul];abel,
      norm_smul,Real.norm_of_nonneg (sub_nonneg.mpr hR.le),hn,mul_one]
  have he : dist x y = t := by
    rw [dist_eq_norm,show x-y = -(t • D.normal y) by unfold x;abel,norm_neg,
      norm_smul,Real.norm_of_nonneg hp.le,hn,mul_one]
  exact ⟨(ball_subset_ball' (show t + dist x b ≤ R by linarith)).trans (s.inner_ball y hy'),he⟩

lemma cone_balls (D : SmoothDomain d) (hr : 1 < r) :
    ∃ c : ℝ, 0 < c ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ D.boundary,
      ∀ x ∈ closedBall (D.parallelMap t y) (4*(c*t)), InCone D r y x := by
  let c := (r-1)/(8*(r+1))
  have hp : 0 < r := by linarith
  have hc : 0 < c := by unfold c;apply div_pos <;> linarith
  have he : 4*c + 1 < r*(1-4*c) := by unfold c;field_simp;nlinarith
  have he' : 4*c < 1 := by nlinarith
  refine ⟨c,hc,?_⟩
  filter_upwards [inside_normal D,self_mem_nhdsWithin] with t ht ht'
  intro p hpy x hx
  obtain ⟨hi,hd⟩ := ht p hpy
  have ht0 : 0 < t := ht'
  have hδ : dist x (D.parallelMap t p) ≤ 4*(c*t) := hx
  have hd' : dist x p ≤ (4*c+1)*t := by
    linarith [dist_triangle x (D.parallelMap t p) p]
  have hl : (1-4*c)*t ≤ infDist x D.boundary := by
    apply (le_infDist (show D.boundary.Nonempty from ⟨p,hpy⟩)).mpr
    intro y hy
    have hy' : t ≤ dist y (D.parallelMap t p) := by
      by_contra! hm
      exact (show D.ρ y < 0 from hi (mem_ball.mpr hm)).ne hy
    linarith [dist_triangle y x (D.parallelMap t p),dist_comm x y]
  exact ⟨hi (mem_ball.mpr (by nlinarith)),hd'.trans_lt
    ((mul_lt_mul_of_pos_right he ht0).trans_le (by rw [mul_assoc];gcongr))⟩

lemma parallel_gradient (D : SmoothDomain d) (hd : 0 < d) (hr : 1 < r)
    (hf : ∀ x ∈ D.inner, solvesLaplace f x) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ D.boundary, ∀ M : ℝ,
      (∀ x, InCone D r y x → |f x| ≤ M) → ∀ v : V, ‖v‖ = 1 →
        t * |pd v f (D.parallelMap t y)| ≤ K*M := by
  obtain ⟨c,hc,he⟩ := cone_balls D hr
  refine ⟨2*d/c,by positivity,?_⟩
  filter_upwards [he,self_mem_nhdsWithin] with t ht hp
  intro y hy M hm v hv
  have hp' : 0 < t := hp
  have h := harmonic_gradient hd D.isOpen_inner hf (by positivity : 0 < c*t)
    (c := D.parallelMap t y) (fun x hx => (ht y hy x hx).1) (fun x hx => hm _ (ht y hy x hx)) hv
  rw [div_mul_eq_mul_div,le_div_iff₀' hc,← mul_assoc]
  exact h

end Szego.Geometry.NT
