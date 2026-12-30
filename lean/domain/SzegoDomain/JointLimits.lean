import Mathlib.Analysis.Normed.Operator.BanachSteinhaus
import SzegoDomain.JointPreimage

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Joint
open KS Szego.Model NT Variation
variable {n d : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

section Banach

variable {X E Y : Type} [NormedAddCommGroup X] [NormedSpace ℝ X] [CompleteSpace X]
  [NormedAddCommGroup E] [NormedSpace ℝ E] [NormedAddCommGroup Y] [NormedSpace ℝ Y]
  {Ω : Set E} {x : E}

lemma limit_linear {f : X → Y} {L : ℕ → X →L[ℝ] Y}
    (hf : ∀ u, Tendsto (fun j => L j u) atTop (𝓝 (f u))) :
    ∃ A : X →L[ℝ] Y, ∀ u, A u = f u := by
  obtain ⟨B,hB⟩ := banach_steinhaus (g := L) (fun u => by
    obtain ⟨C,hC⟩ := (hf u).norm.bddAbove_range
    exact ⟨C,fun j => hC (mem_range_self j)⟩)
  let A : X →ₗ[ℝ] Y := {
    toFun := f
    map_add' := fun u v => tendsto_nhds_unique (hf _) (by
      simp only [map_add];exact (hf u).add (hf v))
    map_smul' := fun t u => tendsto_nhds_unique (hf _) (by
      simp only [map_smul,RingHom.id_apply];exact tendsto_const_nhds.smul (hf u)) }
  have he (u) : ‖A u‖ ≤ B * ‖u‖ := le_of_tendsto (hf u).norm
    (Eventually.of_forall fun j => ((L j).le_opNorm u).trans
      (mul_le_mul_of_nonneg_right (hB j) (norm_nonneg _)))
  exact ⟨A.mkContinuous B he,fun _ => rfl⟩

/-- Pointwise continuous dependence on Banach data passes to the full
Fréchet derivative. No derivative bounds are assumed in this step. -/
lemma derivative_linear (ho : IsOpen Ω) (hx : x ∈ Ω) (F : X → E → Y)
    (hd : ∀ u, DifferentiableAt ℝ (F u) x)
    (he : ∀ y ∈ Ω, ∃ A : X →L[ℝ] Y, ∀ u, A u = F u y) :
    ∃ A : X →L[ℝ] E →L[ℝ] Y, ∀ u, A u = fderiv ℝ (F u) x := by
  classical
  choose B hB using he
  have hdir (v : E) : ∃ L : X →L[ℝ] Y, ∀ u, L u = fderiv ℝ (F u) x v := by
    let y (j : ℕ) := x + scaleTime j • v
    have hy : Tendsto y atTop (𝓝 x) := by
      have ht := tendsto_const_nhds (x := x) |>.add
        ((tendsto_nhdsWithin_iff.mp scale_limit).1.smul (tendsto_const_nhds (x := v)))
      rw [zero_smul,add_zero] at ht;exact ht
    let L (j : ℕ) : X →L[ℝ] Y := if h : y j ∈ Ω then
      (scaleTime j)⁻¹ • (B (y j) h - B x hx) else 0
    refine limit_linear (L := L) fun u => ?_
    have ht := ((hd u).hasFDerivAt.hasLineDerivAt v).tendsto_slope_zero.comp
      (scale_limit.mono_right (nhdsGT_le_nhdsNE 0))
    refine ht.congr' ?_
    filter_upwards [hy.eventually (ho.mem_nhds hx)] with j hj
    dsimp only [L,Function.comp_apply]
    change y j ∈ Ω at hj
    rw [dite_eq_left hj,smul_apply,sub_apply,hB,hB]
  choose L hL using hdir
  let A : X →ₗ[ℝ] E →L[ℝ] Y := {
    toFun := fun u => fderiv ℝ (F u) x
    map_add' := by
      intro u w
      ext v
      rw [add_apply,← hL,← hL,← hL,map_add]
    map_smul' := by
      intro t u
      ext v
      rw [smul_apply,RingHom.id_apply,← hL,← hL,map_smul] }
  obtain ⟨C,hC⟩ := banach_steinhaus (g := fun v : sphere (0:E) 1 => L v) (by
    intro u
    refine ⟨‖fderiv ℝ (F u) x‖,fun v => ?_⟩
    rw [hL]
    simpa only [mem_sphere_zero_iff_norm.mp v.property,mul_one] using
      (fderiv ℝ (F u) x).le_opNorm (v : E))
  have hb (u) : ‖A u‖ ≤ |C| * ‖u‖ := by
    refine ContinuousLinearMap.opNorm_le_of_unit_norm (by positivity) fun v hv => ?_
    change ‖fderiv ℝ (F u) x v‖ ≤ _
    rw [← hL]
    exact ((L v).le_opNorm u).trans (mul_le_mul_of_nonneg_right
      ((hC ⟨v,mem_sphere_zero_iff_norm.mpr hv⟩).trans (le_abs_self C)) (norm_nonneg _))
  exact ⟨A.mkContinuous _ hb,fun _ => rfl⟩


end Banach

end Szego.Geometry.Para.Joint
