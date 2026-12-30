import SzegoDomain.RegularLayer

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma bound_to_wall {U : Set V} (ho : IsOpen U) {F : V → E}
    (hc : ContinuousOn F (closure D.inner)) {A : V →L[ℝ] E} {ε : ℝ}
    (hl : ∀ x ∈ U ∩ D.inner, ∀ y ∈ U ∩ D.inner,
      ‖F x - F y - A (x-y)‖ ≤ ε * ‖x-y‖)
    {x y : V} (hx : x ∈ U ∩ closure D.inner) (hy : y ∈ U ∩ closure D.inner) :
    ‖F x - F y - A (x-y)‖ ≤ ε * ‖x-y‖ := by
  let s := U ∩ D.inner
  have h1 : (x,y) ∈ closure (s ×ˢ s) := by
    rw [closure_prod_eq];exact ⟨ho.inter_closure hx,ho.inter_closure hy⟩
  have h2 := ((hc x hx.2).mono (show s ⊆ closure D.inner from
    inter_subset_right.trans subset_closure)).prodMap
      ((hc y hy.2).mono (show s ⊆ closure D.inner from inter_subset_right.trans subset_closure))
  have h3 : Continuous (fun p : V × V => p.1-p.2) := continuous_fst.sub continuous_snd
  have h4 : Continuous (fun p : E × E => p.1-p.2) := continuous_fst.sub continuous_snd
  exact ContinuousWithinAt.closure_le h1
    ((h4.continuousAt.comp_continuousWithinAt h2).sub
      (A.continuous.comp h3).continuousWithinAt).norm
    ((continuous_const (y := ε)).mul h3.norm).continuousWithinAt
    (fun p hp => hl p.1 hp.1 p.2 hp.2)

lemma closed_differential (D : SmoothDomain d) {F : V → E} {A : V → V →L[ℝ] E}
    (hc : ContinuousOn F (closure D.inner)) (ha : ContinuousOn A (closure D.inner))
    (hi : ∀ x ∈ D.inner, HasFDerivAt F (A x) x) {p : V} (hp : p ∈ closure D.inner) :
    HasFDerivWithinAt F (A p) (closure D.inner) p := by
  by_cases h : p ∈ D.inner
  · exact (hi p h).hasFDerivWithinAt
  have hb : p ∈ D.boundary := by
    rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
    exact ⟨hp,h⟩
  obtain ⟨P,G,L,_,hP,hG,hl,hr,he,_,_⟩ := flatten_chart D hb
  obtain ⟨K,t,ht,hK⟩ := (hP.contDiffAt (x := p) |>.of_le
    (show (1:ℕ∞ω) ≤ ∞ by simp)).exists_lipschitzOnWith
  rw [hasFDerivWithinAt_iff_isLittleO,Asymptotics.isLittleO_iff]
  intro c hpos
  let ε := c/(K+1)
  have hε : 0 < ε := by unfold ε; positivity
  let R := fun y => F y - A p y
  let B := fun z => (A (G z) - A p).comp (fderiv ℝ G z)
  let T := G ⁻¹' closure D.inner
  have hp' : G (P p) = p := hl.self_of_nhds
  have h0 : ContinuousWithinAt A (closure D.inner) (G (P p)) := by rw [hp'];exact ha p hp
  have h1 : ContinuousWithinAt B T (P p) :=
    ((h0.comp hG.continuousAt.continuousWithinAt (mapsTo_preimage _ _)).sub
      continuousWithinAt_const).clm_comp (hG.continuousAt_fderiv (by simp)).continuousWithinAt
  have h2 : ‖B (P p)‖ < ε := by simp [B,hp',hε]
  have h3 := eventually_nhdsWithin_iff.mp (h1.norm.tendsto.eventually (gt_mem_nhds h2))
  have h4 := (hG.of_le (show (1:ℕ∞ω) ≤ ∞ by simp)).eventually (by simp)
  obtain ⟨r,hr',hs⟩ := Metric.mem_nhds_iff.mp (hr.and (h3.and h4))
  let S := ball (P p) r ∩ {z | L z < L p}
  have hS : Convex ℝ S := (convex_ball _ _).inter
    (convex_halfSpace_lt (show IsLinearMap ℝ L from ⟨map_add L,map_smul L⟩) _)
  have hin (z) (hz : z ∈ S) : G z ∈ D.inner := by
    change D.ρ (G z) < 0
    rw [← he,(hs hz.1).1,map_sub]
    exact sub_neg.mpr hz.2
  have hd (z) (hz : z ∈ S) : HasFDerivWithinAt (R ∘ G) (B z) S z :=
    (((hi _ (hin z hz)).fun_sub (A p).hasFDerivAt).comp z
      (((hs hz.1).2.2).differentiableAt (by simp)).hasFDerivAt).hasFDerivWithinAt
  have hbd (z) (hz : z ∈ S) : ‖B z‖ ≤ ε :=
    ((hs hz.1).2.1 (subset_closure (hin z hz))).le
  obtain ⟨U,hU,ho,hu⟩ := _root_.mem_nhds_iff.mp ((hP.continuous.continuousAt
    (x := p)).eventually (ball_mem_nhds (P p) hr') |>.and (hl.and ht))
  have hm (x) (hx : x ∈ U ∩ D.inner) : P x ∈ S := by
    refine ⟨(hU hx.1).1,?_⟩
    change L (P x) < L p
    rw [← sub_neg,← map_sub,he]
    exact hx.2
  have hlocal (x) (hx : x ∈ U ∩ D.inner) (y) (hy : y ∈ U ∩ D.inner) :
      ‖F x - F y - A p (x-y)‖ ≤ c * ‖x-y‖ := by
    have hbnd := hS.norm_image_sub_le_of_norm_hasFDerivWithin_le hd hbd (hm y hy) (hm x hx)
    have hdist := hK.dist_le_mul _ (hU hx.1).2.2 _ (hU hy.1).2.2
    rw [dist_eq_norm,dist_eq_norm] at hdist
    rw [Function.comp_apply,Function.comp_apply,(hU hx.1).2.1,(hU hy.1).2.1] at hbnd
    rw [map_sub,show F x - F y - (A p x - A p y) = R x - R y by unfold R;abel]
    refine hbnd.trans ((mul_le_mul_of_nonneg_left hdist hε.le).trans ?_)
    rw [← mul_assoc]
    exact mul_le_mul_of_nonneg_right (by
      unfold ε
      rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
      nlinarith) (norm_nonneg _)
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ho.mem_nhds hu)] with x hx hx'
  exact bound_to_wall ho hc hlocal ⟨hx',hx⟩ ⟨hu,hp⟩

end KS
end Szego.Geometry
