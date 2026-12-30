import SzegoDomain.InnerSurfaces

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d} {a : Space d} {P : ℕ → SmoothDomain d}

theorem Exhaustion.approach (h : Exhaustion D a P) {δ : ℝ} (hδ : 0 < δ) :
    ∀ᶠ i in atTop, ∀ x ∈ (P i).boundary, ∃ p, Near D x p ∧ ‖x-p‖ < δ := by
  let K := closure D.inner \ thickening δ D.boundary
  have hk : IsCompact K := D.isCompact_closure_inner.diff isOpen_thickening
  have hs : K ⊆ ⋃ i, (P i).inner := by
    rw [h.cover]
    intro x hx
    by_contra he
    have hx' : x ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
      exact ⟨hx.1,he⟩
    exact hx.2 (mem_thickening_iff.mpr ⟨x,hx',by rw [dist_self];exact hδ⟩)
  obtain ⟨N,hN⟩ := hk.elim_directed_cover _ (fun i => (P i).isOpen_inner) hs h.mono.directed_le
  filter_upwards [eventually_ge_atTop N] with i hi
  intro x hx
  have hx' := h.inside i (wall_closure (P i) hx)
  have ht : x ∈ thickening δ D.boundary := by
    by_contra hn
    have hb := h.mono hi (hN (show x ∈ K from ⟨subset_closure hx',hn⟩))
    exact (show (P i).ρ x < 0 from hb).ne hx
  obtain ⟨y,hy,he⟩ := mem_thickening_iff.mp ht
  rw [dist_eq_norm] at he
  obtain ⟨p,hp,hmin⟩ := D.isCompact_boundary.exists_isMinOn ⟨y,hy⟩
    (show ContinuousOn (fun q => ‖x-q‖) D.boundary from (continuous_const.sub continuous_id).norm.continuousOn)
  exact ⟨p,⟨hx',hp,fun _ hq => hmin hq⟩,lt_of_le_of_lt (hmin hy) he⟩

theorem inner_constant {A : Type*} [NormedAddCommGroup A] [NormedSpace ℝ A] [CompleteSpace A]
    (h : Exhaustion D a P) {f : V → A} {b c : A}
    (hi : ∀ i, Integrable f (P i).surfaceMeasure)
    (he : ∀ i, (∫ y, f y ∂(P i).surfaceMeasure) = c)
    (hm : ∀ ε : ℝ, 0 < ε → ∃ δ : ℝ, 0 < δ ∧
      ∀ x p, Near D x p → ‖x-p‖ < δ → ‖f x-b‖ ≤ ε) :
    c = D.surfaceMeasure.real univ • b := by
  have hε (ε : ℝ) (hp : 0 < ε) :
      ‖c-D.surfaceMeasure.real univ • b‖ ≤ ε * D.surfaceMeasure.real univ := by
    have h1 := (tendsto_const_nhds (x := c) |>.sub (h.area.smul (tendsto_const_nhds (x := b)))).norm
    have h2 := h.area.const_mul ε
    apply le_of_tendsto_of_tendsto h1 h2
    obtain ⟨δ,hδ,hf⟩ := hm ε hp
    filter_upwards [h.approach hδ] with i hh
    have e := norm_integral_le_of_norm_le_const (μ := (P i).surfaceMeasure)
      (f := fun y => f y - b) (C := ε) (by
        filter_upwards [(P i).ae_mem_boundary] with y hy
        obtain ⟨p,hp,ht⟩ := hh y hy
        exact hf y p hp ht)
    rw [integral_sub (hi i) (integrable_const _),integral_const,he i] at e
    exact e
  have ht : Tendsto (fun ε : ℝ => ε) (𝓝[>] 0) (𝓝 0) := tendsto_id.mono_left nhdsWithin_le_nhds
  have e := ge_of_tendsto (ht.mul_const (D.surfaceMeasure.real univ))
    (eventually_of_mem self_mem_nhdsWithin hε)
  rw [zero_mul] at e
  exact sub_eq_zero.mp (norm_le_zero_iff.mp e)

lemma regular_green (Q : SmoothDomain d) {g G : V → Ops d}
    (hg : ∀ x ∈ closure Q.inner, ContDiffAt ℝ 1 g x)
    (hG : ∀ x ∈ closure Q.inner, ContDiffAt ℝ 1 G x)
    (hr : ∀ x ∈ Q.inner, rightD (axes d) (coords d ∘ axes d) g x = 0)
    (hl : ∀ x ∈ Q.inner, leftD (axes d) (coords d ∘ axes d) G x = 0) :
    Integrable (fun y => g y * (normalMatrix Q y * G y)) Q.surfaceMeasure ∧
    (∫ y, g y * (normalMatrix Q y * G y) ∂Q.surfaceMeasure) = 0 := by
  let J := greenForm (coords d) g G
  let U := {y | ContDiffAt ℝ 1 J y}
  have hopen : IsOpen U := isOpen_iff_mem_nhds.mpr fun y hy =>
    (show ContDiffAt ℝ 1 J y from hy).eventually (by simp)
  have hs : ContDiffOn ℝ 1 J U := fun _ hy =>
    (show ContDiffAt ℝ 1 J _ from hy).contDiffWithinAt
  have hsub : {y | Q.ρ y ≤ 0} ⊆ U := by
    rw [← Q.closure_inner]
    exact fun y hy => green_smooth (coords d) (hg y hy) (hG y hy)
  have h0 : EqOn (ballDiv J) (fun _ => 0) Q.inner :=
    fun y hy => green_div _ (hg y (subset_closure hy)) (hG y (subset_closure hy)) (hr y hy) (hl y hy)
  have hcf : ContinuousOn J Q.boundary := fun y hy =>
    (green_smooth _ (hg y (wall_closure Q hy)) (hG y (wall_closure Q hy))).continuousAt.continuousWithinAt
  simp_rw [← mul_assoc]
  refine ⟨Q.integrable_of_continuousOn (hcf.clm_apply
    (Q.continuousOn_normal.mono fun y hy => Q.gradient_ne_zero y hy)),?_⟩
  change (∫ y, J y (Q.normal y) ∂Q.surfaceMeasure) = _
  rw [← integral_inner_ballDiv Q hopen hsub hs,
    setIntegral_congr_fun Q.isOpen_inner.measurableSet h0,integral_zero]

set_option maxHeartbeats 400000 in
theorem Exhaustion.reproduces (h : Exhaustion D a P) (hd : 2 ≤ d)
    {G : V → Ops d} (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 1 G x)
    (hl : ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d) G x = 0)
    (i : ℕ) :
    Reproduces (P i).inner (P i).surfaceMeasure a (axes d) (coords d) (surfaceWeight D a G) := by
  intro g hg hr
  obtain ⟨h1,e1⟩ := (smooth_boundary (P i) hd (axes_frame d)).evaluation a (h.pole i) g hg hr
  obtain ⟨h2,e2⟩ := regular_green (P i) hg (fun x hx => hs x (h.inside i hx)) hr
    (fun x hx => hl x (h.inside i (subset_closure hx)))
  let f := fun y => g y * (normalMatrix (P i) y * cauchy (coords d) d a y)
  let w := fun y => g y * (normalMatrix (P i) y * G y)
  have he (y) : g y * surfaceWeight D a G y = (sphereArea d)⁻¹ • f y + w y := by
    unfold f w surfaceWeight normalMatrix baseField
    rw [h.normal i,mul_add,mul_add,mul_smul_comm,mul_smul_comm]
  simp_rw [he]
  have hi : Integrable (fun y => (sphereArea d)⁻¹ • f y) (P i).surfaceMeasure := h1.smul ((sphereArea d)⁻¹)
  refine ⟨hi.add h2,?_⟩
  rw [integral_add hi (show Integrable w (P i).surfaceMeasure from h2),integral_smul,
    show (∫ y, f y ∂(P i).surfaceMeasure) = _ from e1,
    show (∫ y, w y ∂(P i).surfaceMeasure) = _ from e2,add_zero,
    inv_smul_smul₀ (sphereArea_pos (by omega : 0 < d)).ne']

end KS
end Szego.Geometry
