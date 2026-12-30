import SzegoDomain.CutEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma collar_maximum (D : SmoothDomain d) (hd : 0 < d)
    (l : Ops d →L[ℝ] ℝ) (b : ℝ) {k : OperatorWall D}
    (hm : k ∈ traceSpace D (coords d)) (hk : ∀ᵐ y ∂D.surfaceMeasure, l (k y) ≤ b) :
    ∃ δ : ℝ, 0 < δ ∧ ∀ x ∈ D.inner, -δ < D.ρ x →
      l (cauchyExtension D (coords d) k x) ≤ b := by
  obtain ⟨δ,hδ,hp⟩ := positive_barrier D
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn (slope_cont D δ)
  let L := l.compLpL 2 D.surfaceMeasure
  have h : ∀ x ∈ D.inner, -δ < D.ρ x → positiveDeviation D l b k x = 0 := by
    refine collar_limit D hp (positiveDeviation D l b) ?_ ?_ (fun h => 3 * |C| * ‖L (h-k)‖^2)
      (by fun_prop) (positive_energy D hd l b δ C hC hk) hm (by simp)
    · intro h x hx
      have ht := (extension_regular D hd (axes_frame d) h hx).1.continuousAt
      have h1 := (l.continuous.continuousAt.comp ht).sub (continuousAt_const (y := b))
      exact (Real.continuous_sqrt.continuousAt.comp
        (cut_smooth.continuous.continuousAt.comp h1)).continuousWithinAt
    · intro x hx
      have ht := (extension_jet D (coords d) hx 0).1
      exact Real.continuous_sqrt.comp (cut_smooth.continuous.comp
        ((l.continuous.comp ht).sub continuous_const))
  refine ⟨δ,hδ,fun x hx hs => le_of_not_gt fun hn => ?_⟩
  exact (Real.sqrt_pos.mpr (cut_pos (sub_pos.mpr hn))).ne' (h x hx hs)

theorem hardy_maximum (D : SmoothDomain d) (hd : 0 < d)
    (l : Ops d →L[ℝ] ℝ) (b : ℝ) (k : traceSpace D (coords d))
    (hk : ∀ᵐ y ∂D.surfaceMeasure, l (k.val y) ≤ b) :
    ∀ x ∈ D.inner, l (hardyField D (coords d) k x) ≤ b := by
  obtain ⟨δ,hδ,hc⟩ := collar_maximum D hd l b k.property hk
  intro x hx
  have hn : 0 < -D.ρ x := neg_pos.mpr hx
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ ∧ t < -D.ρ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with t ht h1 h2
    exact ⟨ht,h1,h2⟩
  obtain ⟨t,⟨P,hP⟩,ht,hδ',hx'⟩ := ((shifted_domain D).and hsmall).exists
  have hpos : 0 < t := ht
  have hlt : t < δ := hδ'
  have hin : x ∈ P.inner := by
    change P.ρ x < 0
    rw [hP]
    linarith [show t < -D.ρ x from hx']
  have hs : closure P.inner ⊆ D.inner := by
    rw [P.closure_inner,hP]
    exact fun y hy => show D.ρ y < 0 from lt_of_lt_of_le (lt_add_of_pos_right _ hpos) hy
  let T := hardyExtension D hd (axes_frame d)
  let v := fun y => l (T.ext k y)
  have hv (y) (hy : y ∈ closure P.inner) : ContDiffAt ℝ 2 v y :=
    l.contDiff.contDiffAt.comp y (T.smooth k y (hs hy))
  have hz (y) (hy : y ∈ P.inner) : lap (axes d) v y = 0 := by
    have hm := hs (subset_closure hy)
    unfold v
    rw [linear_lap l (T.smooth k y hm),T.harmonic _ _ hm,map_zero]
  let i : Fin d := ⟨0,hd⟩
  have hi : innerSL ℝ (axes d i) (axes d i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes d).orthonormal.1 i,one_pow]
  refine maximum_le (b := ⇑(axes d)) (v := v) P.isOpen_inner P.isCompact_closure_inner _ i hi
    (fun y hy => (hv y hy).continuousAt.continuousWithinAt)
    (fun y hy => hv y (subset_closure hy)) hz b ?_ (subset_closure hin)
  intro y hy
  apply hc y (hs (frontier_subset_closure hy))
  rw [P.frontier_inner] at hy
  change P.ρ y = 0 at hy
  rw [hP] at hy
  linarith

end Szego.Geometry
