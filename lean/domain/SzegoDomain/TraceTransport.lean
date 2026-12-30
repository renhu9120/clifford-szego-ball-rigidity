import SzegoDomain.ParallelTransport

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}
variable {F : Space d → Ops d} {h : OperatorWall D}

def TracePair (D : SmoothDomain d) (F : V → Ops d) (h : OperatorWall D) :=
  ∃ r : ℝ, 1 < r ∧ (∃ g : V → ℝ, MemLp g 2 D.surfaceMeasure ∧
      ∀ᵐ p ∂D.surfaceMeasure, ∀ x, InCone D r p x → ‖F x‖ ≤ g p) ∧
    ∀ᵐ y ∂D.surfaceMeasure, Tendsto F (coneFilter D y r) (𝓝 (h y))

lemma TracePair.radial (hF : TracePair D F h) :
    ∀ᵐ y ∂D.surfaceMeasure, Tendsto (fun t => F (D.parallelMap t y)) (𝓝[>] (0:ℝ)) (𝓝 (h y)) := by
  obtain ⟨r,hr,_,hlim⟩ := hF
  have he := parallel_cone D hr
  filter_upwards [D.ae_mem_boundary,hlim] with y hy hh
  have ht : Tendsto (fun t => D.parallelMap t y) (𝓝[>] (0:ℝ)) (coneFilter D y r) :=
    tendsto_nhdsWithin_iff.mpr ⟨parallel_at D y,he.mono fun _ hu => hu y hy⟩
  exact hh.comp ht

lemma TracePair.green_limit (hF : TracePair D F h) (hc : ContinuousOn F D.inner)
    {J : V → Ops d} (hj : Continuous J) :
    Tendsto (fun t => ∫ y, J y * normalMatrix (D.parallelDomain t) y * F y
        ∂(D.parallelDomain t).surfaceMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ y, J y * normalMatrix D y * h y ∂D.surfaceMeasure)) := by
  have trad := hF.radial
  obtain ⟨r,hr,⟨u,hu,hg⟩,_⟩ := hF
  have he := parallel_cone D hr
  obtain ⟨C,hC,hb⟩ := D.exists_abs_parallelJacobian_le
  obtain ⟨B,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hj.continuousOn
  let M := C * (|B| * ‖coords d‖)
  have hM : 0 ≤ M := by unfold M;positivity
  let g := fun t y => J y * normalMatrix (D.parallelDomain t) y * F y
  let G := fun t y => D.parallelJacobian t y • g t (D.parallelMap t y)
  have ha : ∀ᶠ t : ℝ in 𝓝[>] 0, AEStronglyMeasurable (G t) D.surfaceMeasure ∧
      (∫ y, g t y ∂(D.parallelDomain t).surfaceMeasure) = ∫ y, G t y ∂D.surfaceMeasure := by
    filter_upwards [parallel_inside D] with t ht
    have hs : |t| * D.collarLip < 1 := lt_of_le_of_lt ht.2.2 (by norm_num)
    let P := D.parallelDomain t
    let U := D.inner ∩ {y | gradient P.ρ y ≠ 0}
    have ho : IsOpen U := D.isOpen_inner.inter (isOpen_ne_fun P.continuous_gradient continuous_const)
    have hw : P.boundary ⊆ U := fun y hy => ⟨ht.1 (wall_closure _ hy),P.gradient_ne_zero _ hy⟩
    have hn : ContinuousOn (normalMatrix P) U :=
      (coords d).continuous.comp_continuousOn (P.continuousOn_normal.mono inter_subset_right)
    have hgt : ContinuousOn (g t) U :=
      (hj.continuousOn.mul hn).mul (hc.mono inter_subset_left)
    refine ⟨SmoothDomain.aestronglyMeasurable_of_continuousOn ?_,
      D.integral_parallelDomain_surfaceMeasure hs ho hw hgt⟩
    exact ((D.continuousOn_parallelJacobian hs).mono (fun _ hy => D.gradient_ne_zero _ hy)).smul
      (hgt.comp (D.contDiff_parallelMap t).continuous.continuousOn (fun y hy =>
        hw (by unfold P;rw [D.parallelDomain_boundary hs];exact ⟨y,hy,rfl⟩)))
  refine Tendsto.congr' (ha.mono fun t h => h.2.symm)
    (tendsto_integral_filter_of_dominated_convergence (F := G) (fun y => M*‖u y‖)
      (ha.mono fun _ h => h.1) ?_ (((hu.integrable (by norm_num)).norm).const_mul M) ?_)
  · filter_upwards [parallel_inside D,he] with t ht hk
    filter_upwards [D.ae_mem_boundary,hg] with y hy hg'
    have hxy := hk y hy
    have h1 := (hB _ (subset_closure hxy.1)).trans (le_abs_self B)
    have h2 : ‖normalMatrix (D.parallelDomain t) (D.parallelMap t y)‖ ≤ ‖coords d‖ :=
      ((coords d).le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg (coords d))
        ((D.parallelDomain t).norm_normal_le _))
    have h3 := (hg' _ hxy).trans (le_abs_self _)
    unfold G g
    rw [norm_smul,Real.norm_eq_abs,Real.norm_eq_abs]
    refine (mul_le_mul (hb t ht.2.1 ht.2.2 y) ((norm_mul_le _ _).trans
      (mul_le_mul ((norm_mul_le _ _).trans (mul_le_mul h1 h2 (norm_nonneg _) (abs_nonneg _)))
      h3 (norm_nonneg _) (by positivity))) (norm_nonneg _) hC).trans_eq ?_
    unfold M
    ring
  · filter_upwards [D.ae_mem_boundary,trad] with y hy hf
    have ht := (D.tendsto_parallelJacobian (D.gradient_ne_zero _ hy)).mono_left
      (nhdsWithin_le_nhds (s := Ioi 0))
    have h1 := (hj.tendsto y).comp (parallel_at D y)
    have h2 := ((coords d).continuous.tendsto _).comp (parallel_normal D hy)
    have hs := ht.smul ((h1.mul h2).mul hf)
    rw [one_smul] at hs
    exact hs

end Szego.Geometry.NT
