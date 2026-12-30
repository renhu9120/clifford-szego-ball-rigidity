import SzegoDomain.KSCompensation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma measurableNormal (D : SmoothDomain d) : Measurable D.normal :=
  D.continuous_gradient.norm.measurable.inv.smul D.continuous_gradient.measurable

lemma measurableOffset (D : SmoothDomain d) (t : ℝ) : Measurable (offset D t) := by
  have hm : Measurable (fun _ : V => t) := measurable_const
  exact measurable_id.add (hm.smul (measurableNormal D))

lemma measurableShift (D : SmoothDomain d) (t : ℝ) :
    Measurable (fun p : V × V => shiftVector D t p.1 p.2) := by
  have he : Measurable (fun p : V × V => offset D t p.1 - p.2) :=
    ((measurableOffset D t).comp measurable_fst).sub measurable_snd
  exact (measurable_const.div (he.norm.pow_const _)).smul he

lemma measurableSum (D : SmoothDomain d) (t : ℝ) :
    Measurable (fun p : V × V => kernelSum D t p.1 p.2) := by
  have h := (coords d).continuous.measurable.comp (measurableShift D t)
  have hn : Measurable (normalMatrix D) := (coords d).continuous.measurable.comp (measurableNormal D)
  exact (h.mul (hn.comp measurable_snd)).add ((hn.comp measurable_fst).mul h)

lemma measurableFlux (D : SmoothDomain d) (t : ℝ) :
    Measurable (fun p : V × V => flux D.normal (offset D t p.2) p.1 d) := by
  have he : Measurable (fun p : V × V => offset D t p.2 - p.1) :=
    ((measurableOffset D t).comp measurable_snd).sub measurable_fst
  have h : Continuous (fun p : V × V => ⟪p.1,p.2⟫) := continuous_fst.inner continuous_snd
  exact (h.measurable.comp (((measurableNormal D).comp measurable_fst).prodMk he)).div
    (he.norm.pow_const _)

lemma measurableComp (D : SmoothDomain d) (t : ℝ) {ψ : V → ℝ} (hψ : Continuous ψ) :
    Measurable (fun p : V × V => compensated D ψ t p.1 p.2) := by
  have hl := hψ.measurable.comp (measurable_fst : Measurable (Prod.fst : V × V → V))
  have hr := hψ.measurable.comp (measurable_snd : Measurable (Prod.snd : V × V → V))
  exact (hl.smul (measurableSum D t)).sub
    (((measurable_const.mul hr).mul (measurableFlux D t)).smul measurable_const)

lemma smooth_bounds (D : SmoothDomain d) {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) :
    ∃ L M : ℝ, 0 ≤ L ∧ 0 ≤ M ∧ (∀ x ∈ D.boundary, |ψ x| ≤ M) ∧
      ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, |ψ x - ψ y| ≤ L * ‖x-y‖ := by
  have h : LocallyLipschitzOn D.boundary ψ := by
    intro y _
    have hh : ContDiffAt ℝ 1 ψ y := hs.contDiffAt.of_le (by simp)
    obtain ⟨K,S,hS,hK⟩ := hh.exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩
  obtain ⟨L,hL⟩ := h.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  obtain ⟨M,hM⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hs.continuous.continuousOn
  refine ⟨L,|M|,by positivity,abs_nonneg _,fun x hx => (hM x hx).trans (le_abs_self _),?_⟩
  intro x hx y hy
  simpa only [dist_eq_norm,Real.norm_eq_abs] using hL.dist_le_mul x hx y hy

def tested (D : SmoothDomain d) (ψ : V → ℝ) (f : V → Ops d) (t : ℝ) (p : V × V) :=
  compensated D ψ t p.1 p.2 * f p.2

lemma limit_tested (D : SmoothDomain d) (hd : 2 ≤ d) {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ)
    {f : V → Ops d} (hi : Integrable f D.surfaceMeasure) :
    Tendsto (fun t => ∫ p, tested D ψ f t p ∂doubleWall D) (𝓝[>] (0:ℝ))
      (𝓝 (∫ p, tested D ψ f 0 p ∂doubleWall D)) := by
  obtain ⟨r,s⟩ := smooth_rolling D
  obtain ⟨L,M,hl,hm,hb,he⟩ := smooth_bounds D hs
  let C := M*kernelBound d r + 2*scalarC d r L M * ‖(1:Ops d)‖
  have hint := ((weak_product D hd hi.norm).swap).const_mul C
  refine tendsto_integral_filter_of_dominated_convergence _ ?_ ?_ hint ?_
  · exact Eventually.of_forall fun t => (measurableComp D t hs.continuous).aestronglyMeasurable.mul
      (hi.comp_snd D.surfaceMeasure).aestronglyMeasurable
  · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)] with t ht hr
    filter_upwards [ae_walls D,without_diagonal D hd] with p hp hn
    have h := comp_bound s hd hp.1 hp.2 ht hr hn hl hm (he _ hp.1 _ hp.2) (hb _ hp.1) (hb _ hp.2)
    change ‖compensated D ψ t p.1 p.2 * f p.2‖ ≤ C * (newton p.2 p.1 d * ‖f p.2‖)
    rw [show newton p.2 p.1 d = newton p.1 p.2 d by unfold newton;rw [norm_sub_rev],← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right h (norm_nonneg _))
  · filter_upwards [without_diagonal D hd] with p hp
    exact (comp_tendsto D ψ hp).mul tendsto_const_nhds

end KS
end Szego.Geometry
