import SzegoDomain.FirstSummand

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def normalMatrix (D : SmoothDomain d) (y : V) := coords d (D.normal y)

lemma normal_bounded (D : SmoothDomain d) : MemLp (normalMatrix D) ⊤ D.surfaceMeasure := by
  have hc : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hc) C
    (D.ae_mem_boundary.mono fun y hy => hC y hy)

def normalAction (D : SmoothDomain d) : OperatorWall D →L[ℝ] OperatorWall D :=
  (ContinuousLinearMap.mul ℝ (Ops d)).holderL D.surfaceMeasure ⊤ 2 2
    ((normal_bounded D).toLp _)

lemma normal_ae (D : SmoothDomain d) (h : OperatorWall D) :
    (normalAction D h : V → Ops d) =ᶠ[ae D.surfaceMeasure]
      fun y => normalMatrix D y * h y := by
  have he := (ContinuousLinearMap.mul ℝ (Ops d)).coeFn_holder (r := 2)
    ((normal_bounded D).toLp _) h
  filter_upwards [he,(normal_bounded D).coeFn_toLp] with y hy hn
  exact hy.trans (congrArg (· * h y) hn)

theorem normal_twice (D : SmoothDomain d) (h : OperatorWall D) :
    normalAction D (normalAction D h) = h := by
  apply Lp.ext
  filter_upwards [normal_ae D (normalAction D h),normal_ae D h,D.ae_mem_boundary]
    with y hu hv hy
  rw [hu,hv,← mul_assoc,normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,
    one_pow,one_smul,one_mul]

lemma regular_flux_zero (D : SmoothDomain d) {g f : V → Ops d}
    (hg : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 g y)
    (hf : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 f y)
    (hl : ∀ y ∈ D.inner, leftD (axes d) (coords d ∘ axes d) g y = 0)
    (hr : ∀ y ∈ D.inner, leftD (axes d) (coords d ∘ axes d) f y = 0) :
    (∫ y, trans d (g y) * normalMatrix D y * f y ∂D.surfaceMeasure) = 0 := by
  let G := fun y => trans d (g y)
  let J := greenForm (coords d) G f
  let U := {y | ContDiffAt ℝ 1 J y}
  have hG (y) (hy : y ∈ closure D.inner) : ContDiffAt ℝ 1 G y :=
    (trans d).contDiff.contDiffAt.comp y (hg y hy)
  have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 J y from hy).eventually (by simp)
  have hs : ContDiffOn ℝ 1 J U := fun _ hy =>
    (show ContDiffAt ℝ 1 J _ from hy).contDiffWithinAt
  have hsub : {y | D.ρ y ≤ 0} ⊆ U := by
    rw [← D.closure_inner]
    exact fun y hy => green_smooth (coords d) (hG y hy) (hf y hy)
  have div : EqOn (ballDiv J) (fun _ => 0) D.inner := by
    intro y hy
    refine green_div _ (hG y (subset_closure hy)) (hf y (subset_closure hy)) ?_ (hr y hy)
    have h := rev_mono (axes_pairing d) 0
      ((hg y (subset_closure hy)).differentiableAt (by simp)) (hl y hy)
    simp only [sub_zero] at h
    exact h
  change (∫ y, J y (D.normal y) ∂D.surfaceMeasure) = _
  rw [← integral_inner_ballDiv D hopen hsub hs,
    setIntegral_congr_fun D.isOpen_inner.measurableSet div,integral_zero]

lemma regular_pair_zero (D : SmoothDomain d) {u v : OperatorWall D}
    (hu : u ∈ regularTraces D (coords d)) (hv : v ∈ regularTraces D (coords d)) :
    ⟪toHilbert D u,toHilbert D (normalAction D v)⟫ = 0 := by
  obtain ⟨g,hg,hl,eg⟩ := hu
  obtain ⟨f,hf,hr,ef⟩ := hv
  rw [surface_inner]
  have hi := inner_integrable D u (normalAction D v)
  rw [(Model.tr d).integral_comp_comm hi]
  refine Eq.trans (congrArg (Model.tr d) ?_) (map_zero _)
  refine Eq.trans (integral_congr_ae ?_) (regular_flux_zero D hg hf hl hr)
  filter_upwards [eg,ef,normal_ae D v] with y hy hz hn
  rw [hy,hn,hz,mul_assoc]

end Szego.Geometry
