import SzegoDomain.ProjectionEquation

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

variable {a : Space d → ℝ}

variable {v : OperatorWall D} {x : Space d}

theorem solution_smooth (h : NormalFactor D a) (hd : 2 ≤ d) (k : OperatorWall D)
    {u : WallMap D} (hu : Approximable h u)
    (he : ∀ᵐ y ∂D.surfaceMeasure, integralOp D 0 k y + sphereArea d • k y =
      sphereArea d • zeroOff D u y) :
    ∃ w : WallMap D, Approximable h w ∧ zeroOff D w =ᶠ[ae D.surfaceMeasure] k := by
  obtain ⟨C,hC⟩ := bounded_equation D hd k u he
  let σ := sphereArea d
  have hσ : σ ≠ 0 := (sphereArea_pos (by omega : 0 < d)).ne'
  let g := fun y => zeroOff D u y - σ⁻¹ • integralOp D 0 k y
  have hi := continuousOp D hd (wallLp_int D k) hC
  have hg : ContinuousOn g D.boundary := (zeroOff_cont D u).sub
    ((continuousOn_const (c := σ⁻¹)).smul hi)
  let w := restrictWall D hg
  have hw : zeroOff D w =ᶠ[ae D.surfaceMeasure] k := by
    filter_upwards [D.ae_mem_boundary,he] with y hy hh
    have hh' := congrArg ((sphereArea d)⁻¹ • ·) hh
    rw [smul_add,inv_smul_smul₀ hσ,inv_smul_smul₀ hσ] at hh'
    rw [zeroOff_on _ hy]
    exact (eq_sub_of_add_eq' hh').symm
  refine ⟨w,forcing_regular h hd (corrected_weak h) σ⁻¹ ?_,hw⟩
  suffices heq : σ⁻¹ • (corrected_weak h).op D hd 0 le_rfl w + w = u from heq.symm ▸ hu
  ext y : 1
  have hf : k =ᶠ[ae D.surfaceMeasure] g := by
    filter_upwards [hw,D.ae_mem_boundary] with z hz ht
    rw [← hz,zeroOff_on _ ht];rfl
  have ht : integralOp D 0 g y = integralOp D 0 k y :=
    integral_congr_ae (hf.symm.mono fun z hz => congrArg (kernelSum D 0 y z * ·) hz)
  unfold w
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,corrected_op h hd hg,ht]
  change _ + g y = u y
  unfold g
  rw [zeroOff_on _ y.property,add_sub_cancel]

theorem projection_smooth (D : SmoothDomain d) (hd : 2 ≤ d) (f : Ambient d)
    {v : OperatorWall D} (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] f.val) :
    ∃ G : V → Ops d, SmoothTest D G ∧
      EqOn G (hardyField D (coords d) (projected D v)) D.inner ∧
      G =ᶠ[ae D.surfaceMeasure] szegoProjection D v := by
  obtain ⟨s⟩ := has_collar D
  let q := projectedSource s.factor hd f
  let σ := sphereArea d
  let u := σ⁻¹ • q
  have hu : Approximable s.factor u := (projectedSource_reg s.factor hd f).scale _
  have hq : ∀ᵐ y ∂D.surfaceMeasure, integralOp D 0 (szegoProjection D v) y +
      σ • szegoProjection D v y = σ • zeroOff D u y := by
    filter_upwards [D.ae_mem_boundary,projection_eq s.factor hd f hv] with y hy ht
    rw [ht,zeroOff_on _ hy,zeroOff_on _ hy,show u = σ⁻¹ • q from rfl,
      ContinuousMap.smul_apply,smul_inv_smul₀ (sphereArea_pos (by omega : 0 < d)).ne']
  obtain ⟨w,hw,he⟩ := solution_smooth s.factor hd _ hu hq
  obtain ⟨G,hG,hi,hb⟩ := harmonic_closure s hd w hw (projected D v) he
  exact ⟨G,hG,hi,EventuallyEq.trans (D.ae_mem_boundary.mono fun _ hy => hb hy) he⟩

end KS
end Szego.Geometry
