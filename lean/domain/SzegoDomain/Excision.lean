import Szego.Area
import ClassicalAnalysis.SmoothDomain.SurfaceBounds
import ClassicalAnalysis.SmoothDomain.DomainDivergence

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)

/-- Flux of a divergence-free field away from one pole. We remove the
singularity by the same smooth cutoff in the domain and a small ball. -/
theorem excisionOn {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (D : SmoothDomain d) (hd : 0 < d) {z : V} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ D.inner) {F : V → V →L[ℝ] B}
    (hreg : ∀ y ∈ closure D.inner, y ≠ z → ContDiffAt ℝ 1 F y)
    (hdiv : ∀ y ∈ D.inner, y ≠ z → ballDiv F y = 0) :
    (∫ y, F y (D.normal y) ∂D.surfaceMeasure) =
      sphereFlux (fun y => F (z+y)) r := by
  let χ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let G := fun y => (1-χ y) • F y
  have he (y) (hy : r/2 ≤ dist y z) : G y = F y := by
    have hz : χ y = 0 := χ.zero_of_le_dist hy
    simp [G,hz]
  let U := {y | ContDiffAt ℝ 1 G y}
  have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 G y from hy).eventually (by simp)
  have hs : ContDiffOn ℝ 1 G U := fun _ hy =>
    (show ContDiffAt ℝ 1 G _ from hy).contDiffWithinAt
  have hU : closure D.inner ⊆ U := by
    intro y hy
    change ContDiffAt ℝ 1 G y
    by_cases h : y = z
    · subst y
      refine (contDiffAt_const (c := (0 : V →L[ℝ] B))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds z χ.rIn_pos] with x hx
      simp [G,χ.one_of_mem_closedBall hx]
    · have hχ : ContDiff ℝ 1 χ := χ.contDiff
      exact (contDiffAt_const.sub hχ.contDiffAt).smul (hreg y hy h)
  have hz (y) (hin : y ∈ D.inner) (hy : y ∉ ball z r) : ballDiv G y = 0 := by
    have hd' : r ≤ dist y z := le_of_not_gt (fun h => hy h)
    have hh : G =ᶠ[𝓝 y] F :=
      eventually_of_mem (isOpen_lt continuous_const (continuous_id.dist continuous_const)
        |>.mem_nhds (show y ∈ {u | r/2 < dist u z} by
          change r/2 < dist y z; linarith)) (fun u hu => he u (le_of_lt hu))
    have hn : y ≠ z := fun eq => hy (by rw [eq]; exact mem_ball_self hr)
    unfold ballDiv
    rw [hh.fderiv_eq]
    exact hdiv y hin hn
  have hsub : ball z r ⊆ D.inner := ball_subset_closedBall.trans hb
  have hg : (∫ y, F y (D.normal y) ∂D.surfaceMeasure) =
      ∫ y, G y (D.normal y) ∂D.surfaceMeasure := by
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    have hy' : y ∈ frontier D.inner := by rwa [D.frontier_inner]
    rw [D.isOpen_inner.frontier_eq] at hy'
    have hh : y ∉ D.inner := hy'.2
    have hdist : r ≤ dist y z := le_of_not_gt (fun h => hh (hsub h))
    rw [he y (by linarith)]
  have eq : EqOn (ballDiv G) ((ball z r).indicator (ballDiv G)) D.inner := by
    intro y hy
    by_cases hp : y ∈ ball z r
    · rw [indicator_of_mem hp]
    · rw [indicator_of_notMem hp,hz y hy hp]
  have hsU : {y | D.ρ y ≤ 0} ⊆ U := by rwa [← D.closure_inner]
  rw [hg, ← integral_inner_ballDiv D hopen hsU hs,
    setIntegral_congr_fun D.isOpen_inner.measurableSet eq, setIntegral_indicator measurableSet_ball,
    inter_eq_self_of_subset_right hsub,
    integral_ball_ballDiv_center hd hopen hs z hr (hb.trans (subset_closure.trans hU))]
  unfold sphereFlux
  apply integral_congr_ae
  filter_upwards with w
  have hu : dist (z + r • (w : V)) z = r := by
    rw [dist_eq_norm,add_sub_cancel_left,norm_smul,norm_coe_unitSphere,mul_one,Real.norm_of_nonneg hr.le]
  rw [he _ (show r/2 ≤ dist (z + r • (w : V)) z by linarith)]

theorem excision {B : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B] [CompleteSpace B]
    (D : SmoothDomain d) (hd : 0 < d) {z : V} {r : ℝ} (hr : 0 < r)
    (hb : closedBall z r ⊆ D.inner) {F : V → V →L[ℝ] B}
    (hreg : ∀ y, y ≠ z → ContDiffAt ℝ 1 F y)
    (hdiv : ∀ y, y ≠ z → ballDiv F y = 0) :
    (∫ y, F y (D.normal y) ∂D.surfaceMeasure) =
      sphereFlux (fun y => F (z+y)) r := by
  exact excisionOn D hd hr hb (fun y _ => hreg y) (fun y _ => hdiv y)

end Szego.Geometry
