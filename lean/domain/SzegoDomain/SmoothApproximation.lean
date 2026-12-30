import SzegoDomain.JetRecurrence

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

lemma smooth_datum (h : NormalFactor D a) {z : V} (hz : z ∈ D.inner) :
    ∃ q : Ambient d, EqOn q.val (cauchyDatum D z) D.boundary := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds hz)
  let χ : ContDiffBump z := ⟨r/4,r/2,by positivity,by linarith⟩
  let F := fun x => ((sphereArea d)⁻¹ • coords d (smoothNormal D a x)) * cauchy (coords d) d z x
  let G := fun x => (1-χ x) • F x
  have hs : ContDiff ℝ ∞ G := by
    rw [contDiff_iff_contDiffAt]
    intro x
    by_cases hx : x = z
    · subst x
      refine (contDiffAt_const (c := (0 : Ops d))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds z χ.rIn_pos] with y hy
      simp [G,χ.one_of_mem_closedBall hy]
    · have hχ : ContDiff ℝ ∞ χ := χ.contDiff
      have hF : ContDiffAt ℝ ∞ F x :=
        ((contDiffAt_const (c := (sphereArea d)⁻¹)).smul
          ((coords d).contDiff.comp h.smooth).contDiffAt).mul (cauchy_smooth _ hx)
      exact ((contDiffAt_const (c := (1:ℝ))).sub hχ.contDiffAt).smul hF
  refine ⟨⟨G,hs⟩,fun x hx => ?_⟩
  have ho : r < dist x z := by
    by_contra! hl
    exact (show D.ρ x < 0 from hb (mem_closedBall.mpr hl)).ne hx
  have he : χ x = 0 := χ.zero_of_le_dist (by change r/2 ≤ _;linarith)
  change G x = _
  simp only [G,he,sub_zero,one_smul,F,h.onWall hx,cauchyDatum,normalWeight]

def correctedFamily (D : SmoothDomain d) (a : V → ℝ) : Family d :=
  fun t => regularPower (-(d:ℝ)/2) t (corrected D a)

lemma corrected_weak (h : NormalFactor D a) : WeakFamily d (correctedFamily D a) :=
  .core _ (corrected_zero h)

lemma corrected_op (h : NormalFactor D a) (hd : 2 ≤ d) {f : V → Ops d}
    (hf : ContinuousOn f D.boundary) (x : D.boundary) :
    (corrected_weak h).op D hd 0 le_rfl (restrictWall D hf) x =
      integralOp D 0 f x := by
  rw [WeakFamily.op_apply,applyKernel,integralOp]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic (x : V)
    (by rw [D.frontier_inner];exact x.property)] with y hy hn
  simp only [correctedFamily,regularPower,radiusSq,add_zero,
    weight_power (norm_pos_iff.mpr (sub_ne_zero.mpr hn)),corrected_wall h x.property hy,
    kernel_numerator,zeroOff_on _ hy]
  rfl

theorem smooth_approximation (h : NormalFactor D a) (hd : 2 ≤ d)
    {z : V} (hz : z ∈ D.inner) :
    Approximable h (restrictWall D (trace_continuous D hd hz)) := by
  obtain ⟨q,hq⟩ := smooth_datum h hz
  apply regular_equation h hd (corrected_weak h) (sphereArea d)⁻¹ q
  ext x : 1
  rw [ContinuousMap.add_apply,ContinuousMap.smul_apply,corrected_op h hd]
  have he := congrArg ((sphereArea d)⁻¹ • ·) (equation_everywhere D hd hz x)
  have hp := (sphereArea_pos (by omega : 0 < d)).ne'
  rw [smul_add,inv_smul_smul₀ hp,inv_smul_smul₀ hp,← hq x.property] at he
  exact he

end KS
end Szego.Geometry
