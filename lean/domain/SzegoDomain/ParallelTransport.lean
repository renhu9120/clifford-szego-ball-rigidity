import ClassicalAnalysis.SmoothDomain.ParallelDomain
import SzegoDomain.ConeTraces

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma parallel_cone (D : SmoothDomain d) {r : ℝ} (hr : 1 < r) :
    ∀ᶠ t in 𝓝[>] (0:ℝ), ∀ y ∈ D.boundary, InCone D r y (D.parallelMap t y) := by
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
  have hb : t ≤ infDist x D.boundary := by
    apply (le_infDist (show D.boundary.Nonempty from ⟨y,hy⟩)).mpr
    intro z hz
    have h : R ≤ dist z b := by
      by_contra! hm
      exact (show D.ρ z < 0 from s.inner_ball _ hy' (mem_ball.mpr hm)).ne hz
    linarith [dist_triangle z x b,dist_comm x z]
  refine ⟨s.inner_ball _ hy' (mem_ball.mpr (hx.trans_lt (by linarith))),?_⟩
  change dist x y < r * infDist x D.boundary
  rw [he]
  exact lt_of_lt_of_le (lt_mul_of_one_lt_left hp hr)
    (mul_le_mul_of_nonneg_left hb (by linarith))

lemma parallel_at (D : SmoothDomain d) (y : V) :
    Tendsto (fun t => D.parallelMap t y) (𝓝[>] (0:ℝ)) (𝓝 y) := by
  have hc : Continuous (fun t : ℝ => y-t • D.collarField y) := by fun_prop
  simpa only [SmoothDomain.parallelMap,zero_smul,sub_zero] using
    (hc.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto

lemma parallel_inside (D : SmoothDomain d) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, closure (D.parallelDomain t).inner ⊆ D.inner ∧
      |t| ≤ 1 ∧ |t| * D.collarLip ≤ 1/2 := by
  obtain ⟨r,hr,hr1,hr2,hs⟩ := D.exists_parallelDomain_subset
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t hp ht
  have h1 : 0 < t := hp
  have h2 : t ≤ r := le_of_lt ht
  rw [SmoothDomain.closure_inner,abs_of_pos h1]
  exact ⟨(hs t h1 h2).1,h2.trans hr1,
    (mul_le_mul_of_nonneg_right h2 D.collarLip.2).trans hr2⟩

lemma parallel_normal (D : SmoothDomain d) {y : V} (hy : y ∈ D.boundary) :
    Tendsto (fun t => (D.parallelDomain t).normal (D.parallelMap t y))
      (𝓝[>] (0:ℝ)) (𝓝 (D.normal y)) := by
  have h := (D.tendsto_gradient_parallelDomain y).mono_left
    (nhdsWithin_le_nhds (s := Ioi 0))
  exact (h.norm.inv₀ (norm_ne_zero_iff.mpr (D.gradient_ne_zero _ hy))).smul h

lemma wall_neighborhood (D : SmoothDomain d) {p : V → Prop}
    (hp : ∀ y ∈ D.boundary, ∀ᶠ z in 𝓝 y, p z) :
    ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ y ∈ D.boundary, p (D.parallelMap t y) := by
  have h1 : D.boundary ⊆ interior {x | p x} :=
    fun _ hy => mem_interior_iff_mem_nhds.mpr (hp _ hy)
  obtain ⟨r,hr,hs⟩ := D.isCompact_boundary.exists_thickening_subset_open isOpen_interior h1
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hr)] with t hp ht
  intro y hy
  apply interior_subset (s := {x | p x})
  apply hs
  refine mem_thickening_iff.mpr ⟨y,hy,?_⟩
  rw [dist_eq_norm]
  exact (D.norm_parallelMap_sub_le _ _).trans_lt ((abs_of_pos (show 0 < t from hp)).trans_lt ht)

end Szego.Geometry.NT
