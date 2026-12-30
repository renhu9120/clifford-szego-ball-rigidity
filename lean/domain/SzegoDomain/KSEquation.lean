import SzegoDomain.KSTesting

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def source (D : SmoothDomain d) (a : V) (t : ℝ) (x : V) :=
  normalMatrix D x * cauchy (coords d) d a (offset D t x)

lemma source_at_zero (D : SmoothDomain d) (a x : V) (hd : 0 < d) :
    source D a 0 x = sphereArea d • cauchyDatum D a x := by
  rw [source,offset,zero_smul,add_zero,cauchyDatum,normalWeight,smul_mul_assoc,smul_smul,
    mul_inv_cancel₀ (sphereArea_pos hd).ne',one_smul]
  rfl

lemma compact_limit {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A]
    (D : SmoothDomain d) {r : ℝ} (hR : 0 < r) (f : ℝ × V → A)
    (hc : ContinuousOn f (Icc (0:ℝ) (r/2) ×ˢ D.boundary)) :
    Tendsto (fun t => ∫ x, f (t,x) ∂D.surfaceMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, f (0,x) ∂D.surfaceMeasure)) := by
  let S := Icc (0:ℝ) (r/2) ×ˢ D.boundary
  obtain ⟨C,hC⟩ := (isCompact_Icc.prod D.isCompact_boundary).exists_bound_of_continuousOn hc
  have ht : ∀ᶠ t in 𝓝[>] (0:ℝ), t ∈ Icc (0:ℝ) (r/2) := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
      (gt_mem_nhds (by positivity : (0:ℝ) < r/2))] with t hp ht
    exact ⟨(show 0 < t from hp).le,(show t < r/2 from ht).le⟩
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_
    (integrable_const _) ?_
  · filter_upwards [ht] with t hp
    have h : ContinuousOn (fun x => f (t,x)) D.boundary :=
      hc.comp (continuous_const.prodMk continuous_id).continuousOn (fun x hx => ⟨hp,hx⟩)
    exact SmoothDomain.aestronglyMeasurable_of_continuousOn h
  · filter_upwards [ht] with t hp
    exact D.ae_mem_boundary.mono fun x hx => hC (t,x) ⟨hp,hx⟩
  · filter_upwards [D.ae_mem_boundary] with y hy
    have H : Tendsto (fun t : ℝ => (t,y)) (𝓝[>] 0) (𝓝[S] (0,y)) :=
      tendsto_nhdsWithin_iff.mpr ⟨(continuous_id.prodMk continuous_const).continuousWithinAt,
        ht.mono fun _ h => ⟨h,hy⟩⟩
    have hmem : (0,y) ∈ S := ⟨⟨le_rfl,by positivity⟩,hy⟩
    have h' : Tendsto f (𝓝[S] (0,y)) (𝓝 (f (0,y))) := hc (0,y) hmem
    exact h'.comp H

lemma source_limit {D : SmoothDomain d} {r : ℝ} (s : Rolling D.inner D.normal r)
    {a : V} (ha : a ∈ D.inner) {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) :
    Tendsto (fun t => ∫ x, ψ x • source D a t x ∂D.surfaceMeasure) (𝓝[>] (0:ℝ))
      (𝓝 (∫ x, ψ x • source D a 0 x ∂D.surfaceMeasure)) := by
  let S := Icc (0:ℝ) (r/2) ×ˢ D.boundary
  let f := fun p : ℝ × V => ψ p.2 • source D a p.1 p.2
  have hR := s.pos
  have hn : ContinuousOn (fun p : ℝ × V => D.normal p.2) S :=
    D.continuousOn_normal.comp continuous_snd.continuousOn
      (fun _ hp => D.gradient_ne_zero _ hp.2)
  have ho : ContinuousOn (fun p : ℝ × V => offset D p.1 p.2) S :=
    continuous_snd.continuousOn.add (continuous_fst.continuousOn.smul hn)
  have he (p : ℝ × V) (hp : p ∈ S) : offset D p.1 p.2 ≠ a := by
    rcases hp.1.1.eq_or_lt with h|h
    · rw [← h,offset,zero_smul,add_zero]
      exact fun eq => (show D.ρ a < 0 from ha).ne (eq ▸ hp.2)
    exact fun eq => offset_outside s h (lt_of_le_of_lt hp.1.2 (by linarith)) hp.2
      (eq.symm ▸ subset_closure ha)
  have hK : ContinuousOn (fun p : ℝ × V => cauchy (coords d) d a (offset D p.1 p.2)) S :=
    (show ContinuousOn (cauchy (coords d) d a) ({a}ᶜ : Set V) from fun _ hy =>
      (cauchy_smooth _ hy).continuousAt.continuousWithinAt).comp ho (fun p hp => he p hp)
  have hc : ContinuousOn f S :=
    (hs.continuous.comp continuous_snd).continuousOn.smul
      (((coords d).continuous.comp_continuousOn hn).mul hK)
  exact compact_limit D s.pos f hc

lemma test_identity (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {ψ : V → ℝ} (hs : ContDiff ℝ ∞ ψ) :
    let k := (szegoTrace D ha).val
    (∫ x, ψ x • integralOp D 0 k x ∂D.surfaceMeasure) -
      (∫ y, (2 * ψ y * (-(sphereArea d)/2)) • k y ∂D.surfaceMeasure) =
      ∫ x, ψ x • source D a 0 x ∂D.surfaceMeasure := by
  let k := (szegoTrace D ha).val
  have hi : Integrable (k : V → Ops d) D.surfaceMeasure := (trace_mass D (by omega) ha).1
  obtain ⟨r,s⟩ := smooth_rolling D
  have w := smooth_surface D hd
  have h0 (y : V) (hy : y ∈ D.boundary) :
      (∫ x, flux D.normal (offset D 0 y) x d ∂D.surfaceMeasure) = -(sphereArea d)/2 := by
    rw [offset,zero_smul,add_zero]
    exact (w.half _ (by rwa [D.frontier_inner])).2
  refine (test_formula s hd le_rfl s.pos hi hs h0).symm.trans ?_
  apply tendsto_nhds_unique (limit_tested D hd hs hi)
  apply (source_limit s ha hs).congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)]
    with t hp ht
  have hz (y) (hy : y ∈ D.boundary) := (w.outside _ (offset_outside s
    (show 0 < t from hp) (show t < r from ht) hy)).2
  rw [test_formula s hd (show 0 < t from hp).le (show t < r from ht) hi hs hz]
  simp only [mul_zero,zero_smul,integral_zero,sub_zero]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with x hx
  rw [off_integral s hd hp ht ha hx]
  rfl


lemma weak_to_strong {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (D : SmoothDomain d) {k w q : V → A}
    (hi : Integrable k D.surfaceMeasure) (hi' : Integrable w D.surfaceMeasure)
    (hq : Integrable q D.surfaceMeasure)
    (heq : ∀ ψ : V → ℝ, ContDiff ℝ ∞ ψ →
      (∫ x, ψ x • w x ∂D.surfaceMeasure) -
      (∫ y, (2 * ψ y * (-(sphereArea d)/2)) • k y ∂D.surfaceMeasure) =
      ∫ x, ψ x • q x ∂D.surfaceMeasure) :
    ∀ᵐ x ∂D.surfaceMeasure, w x + sphereArea d • k x = q x := by
  let g := fun x => w x + sphereArea d • k x - q x
  have hg : Integrable g D.surfaceMeasure := (hi'.add (hi.smul (sphereArea d))).sub hq
  have hz : ∀ᵐ x ∂D.surfaceMeasure, g x = 0 := by
    apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hg.locallyIntegrable
    intro ψ hs _
    have h1 := Para.scalar_times hs.continuous.continuousOn hi'
    have h2 : Integrable (fun x => ψ x • (sphereArea d • k x)) D.surfaceMeasure :=
      Para.scalar_times hs.continuous.continuousOn (hi.smul (sphereArea d))
    have h3 := Para.scalar_times hs.continuous.continuousOn hq
    have ht := heq ψ hs
    have he (y : V) : (2 * ψ y * (-(sphereArea d)/2)) • k y = -(ψ y • (sphereArea d • k y)) := by
      rw [smul_smul,show 2 * ψ y * (-(sphereArea d)/2) = -(ψ y * sphereArea d) by ring,neg_smul]
    simp_rw [he,integral_neg,sub_neg_eq_add] at ht
    unfold g
    simp_rw [smul_sub,smul_add]
    have h12 : Integrable (fun x => ψ x • w x + ψ x • (sphereArea d • k x))
        D.surfaceMeasure := h1.add h2
    rw [integral_sub h12 h3,integral_add h1 h2,ht,sub_self]
  exact hz.mono fun _ hx => sub_eq_zero.mp hx

/-- The Kerzman-Stein equation with the sign determined by the outward
normal and the positive Clifford representation. -/
theorem kernel_equation (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∀ᵐ x ∂D.surfaceMeasure,
      integralOp D 0 (szegoTrace D ha).val x +
        sphereArea d • (szegoTrace D ha).val x = sphereArea d • cauchyDatum D a x := by
  let k := (szegoTrace D ha).val
  have hp : 0 < d := by omega
  obtain ⟨r,s⟩ := smooth_rolling D
  have hi : Integrable (k : V → Ops d) D.surfaceMeasure := (trace_mass D hp ha).1
  have hi' : Integrable (integralOp D 0 k) D.surfaceMeasure :=
    (product_int s hd le_rfl s.pos hi).integral_prod_left
  have hq : Integrable (source D a 0) D.surfaceMeasure := by
    have h := ((datum_l2 D ha).integrable (by norm_num)).smul (sphereArea d)
    exact h.congr (Eventually.of_forall fun x => (source_at_zero D a x hp).symm)
  have hz := weak_to_strong D hi hi' hq (fun _ hs => test_identity D hd ha hs)
  filter_upwards [hz] with x hx
  exact hx.trans (source_at_zero D a x hp)

end KS
end Szego.Geometry
