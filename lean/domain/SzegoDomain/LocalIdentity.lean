import SzegoDomain.NearCost

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma remove_near (D : SmoothDomain d) (hd : 2 < d)
    {p : V} (hp : p ∈ D.boundary) {f : V → Ops d} (hf : ContinuousOn f D.boundary)
    (hz : f p = 0) {L : ℝ} (hL : 0 ≤ L)
    (hl : ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖f x - f y‖ ≤ L * ‖x-y‖)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ u : OperatorWall D,
      (∀ᵐ y ∂D.surfaceMeasure, y ∈ ball p r → u y = f y) ∧
      ∀ᵐ x ∂D.surfaceMeasure, ‖szegoProjection D u x‖ ≤ ε := by
  obtain ⟨C,hC,h⟩ := small_cost D hd L hL
  obtain ⟨K,hK,hp'⟩ := projection_bound D hd (χ := fun _ => 1)
    contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  let B := (measureUnivNNReal D.surfaceMeasure : ℝ) ^ ((2:ENNReal).toReal)⁻¹
  have hB : 0 ≤ B := by unfold B; positivity
  let t := min 1 (ε / (K*(C+B*(2*L))+1))
  have ht : 0 < t := lt_min zero_lt_one (by positivity)
  have ht' : t ≤ 1 := min_le_left _ _
  let g := nearPart f p (t^2)
  have hc : ContinuousOn g D.boundary := by
    have hm : Continuous (taper (t^2) p) := by unfold taper;fun_prop
    exact hm.continuousOn.smul hf
  have hi := wall_l2 D hc
  let u := hi.toLp g
  have heq : (u : V → Ops d) =ᶠ[ae D.surfaceMeasure] g := hi.coeFn_toLp
  have h1 (x) (hx : x ∈ D.boundary) : ‖g x‖ ≤ 2*L*t^2 :=
    near_bound hp hz hL hl (by positivity) hx
  have hv := h t ht ht' g h1 (fun _ h₁ _ h₂ => near_lip hp hz hL hl (by positivity) h₁ h₂) u heq
  have hn : ‖u‖ ≤ B * (2*L*t^2) := by
    apply Lp.norm_le_of_ae_bound (by positivity)
    filter_upwards [heq,D.ae_mem_boundary] with y hy hb
    rw [hy];exact h1 y hb
  refine ⟨t^2,by positivity,u,?_,?_⟩
  · filter_upwards [heq] with y hy
    intro h0
    rw [hy]
    unfold g nearPart
    rw [taper_one (by positivity) h0,one_smul]
  · filter_upwards [hp' u (C*t) (by positivity) hv] with x hx
    have hu := hx rfl
    refine hu.trans ?_
    have hε := (le_div_iff₀ (by positivity : 0 < K*(C+B*(2*L))+1)).mp
      (show t ≤ ε / (K*(C+B*(2*L))+1) from min_le_right _ _)
    linarith only [hε,ht,mul_le_mul_of_nonneg_left hn hK.le,
      mul_le_mul_of_nonneg_left (show t^2 ≤ t by nlinarith)
        (by positivity : 0 ≤ K*B*(2*L))]

def vanishingDatum (D : SmoothDomain d) (p y : V) :=
  (1 : Ops d) - normalMatrix D y * normalMatrix D p

lemma vanishing_project (D : SmoothDomain d) (p : V) :
    ∃ u : OperatorWall D, ((u : V → Ops d) =ᶠ[ae D.surfaceMeasure] vanishingDatum D p) ∧
      ∀ᵐ y ∂D.surfaceMeasure, szegoProjection D u y = 1 := by
  have hi := wall_l2 D (f := fun _ => (1:Ops d)) continuousOn_const
  let e := hi.toLp _
  have he : e ∈ regularTraces D (coords d) :=
    ⟨fun _ => 1,fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd],hi.coeFn_toLp⟩
  have hu : e ∈ traceSpace D (coords d) :=
    (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure (Submodule.subset_span he)
  let v := rightAction D (normalMatrix D p) e
  have hv := right_invariant D (normalMatrix D p) hu
  refine ⟨e-normalAction D v,?_,?_⟩
  · filter_upwards [Lp.coeFn_sub e (normalAction D v),normal_ae D v,action_ae D (normalMatrix D p) e,
      hi.coeFn_toLp] with y hs hn ha hy
    rw [hs,Pi.sub_apply,hn,show v y = _ from ha,show e y = 1 from hy,one_mul]
    rfl
  · rw [map_sub,szego_fixed D hu,project_normal_zero D hv,sub_zero]
    exact hi.coeFn_toLp

theorem local_identity (D : SmoothDomain d) (hd : 2 < d) (k : OperatorWall D)
    (hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y)) {p : V} (hp : p ∈ D.boundary)
    {ε : ℝ} (he : 0 < ε) :
    ∃ r : ℝ, 0 < r ∧ ∃ φ : SmoothData d, ∀ᵐ x ∂D.surfaceMeasure, x ∈ ball p r →
      ‖szegoProjection D (weighted D k φ) x - 1‖ ≤ ε := by
  obtain ⟨w,hw,hw'⟩ := vanishing_project D p
  let f := vanishingDatum D p
  have hc (x) (hx : x ∈ D.boundary) : ContDiffAt ℝ 1 f x :=
    contDiffAt_const.sub ((normal_c1 D hd.le x hx).mul contDiffAt_const)
  have hz : f p = 0 := by
    unfold f vanishingDatum normalMatrix
    rw [cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hp,one_pow,one_smul,sub_self]
  have hs : LocallyLipschitzOn D.boundary f := by
    intro y hy
    obtain ⟨K,S,hS,hK⟩ := (hc y hy).exists_lipschitzOnWith
    exact ⟨K,S,mem_nhdsWithin_of_mem_nhds hS,hK⟩
  obtain ⟨L,hL⟩ := hs.exists_lipschitzOnWith_of_compact D.isCompact_boundary
  obtain ⟨r,hr,u,hu,hu'⟩ := remove_near D hd hp hL.continuousOn hz L.coe_nonneg
    (fun x hx y hy => by simpa only [dist_eq_norm] using hL.dist_le_mul x hx y hy) (half_pos he)
  have hv : ∀ᵐ y ∂D.surfaceMeasure, y ∈ ball p r → (w-u : OperatorWall D) y = 0 := by
    filter_upwards [hw,hu,Lp.coeFn_sub w u] with y h1 h2 h3
    intro h4
    rw [h3,Pi.sub_apply,h1,h2 h4]
    exact sub_self _
  obtain ⟨φ,hφ⟩ := approximate_away D hd k hk p hr (w-u) hv (half_pos he)
  refine ⟨r/2/4,by positivity,φ,?_⟩
  filter_upwards [hφ,hu',hw',Lp.coeFn_sub (szegoProjection D w) (szegoProjection D u)]
    with y h1 h2 h3 h4
  intro hy
  have e := h1 hy
  rw [map_sub,h4,Pi.sub_apply,h3] at e
  refine (norm_sub_le_norm_sub_add_norm_sub _ (1-szegoProjection D u y) _).trans ?_
  rw [sub_right_comm,sub_self,zero_sub,norm_neg]
  linarith

end KS
end Szego.Geometry
