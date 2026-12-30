import SzegoDomain.JumpPairBase
import SzegoDomain.PrincipalConstant

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

variable {f g H : Space d → Ops d} {L : NNReal}

def regularPart (D : SmoothDomain d) (f : V → Ops d) (x : V) :=
  (sphereArea d)⁻¹ • ∫ y, remainderKernel D (coords d) f x y ∂D.surfaceMeasure

def principal (D : SmoothDomain d) (f : V → Ops d) (p : V) :=
  regularPart D f p + (1/2:ℝ) • f p

def boundaryValue (D : SmoothDomain d) (f : V → Ops d) (p : V) :=
  regularPart D f p + f p

def surfaceClass (D : SmoothDomain d) (f : V → Ops d) :=
  ∃ H : V → Ops d, ∃ L : NNReal, LipschitzWith L H ∧ EqOn H f D.boundary

lemma smooth_class (D : SmoothDomain d) (h : ∀ y ∈ D.boundary, ContDiffAt ℝ 1 f y) :
    surfaceClass D f := by
  obtain ⟨U,ho,hs,_,hn,_⟩ := D.exists_unit_extension
  have ht (x) (hx : x ∈ D.boundary) : ContDiffAt ℝ 1 (fun y => normalMatrix D y * f y) x :=
    ((coords d).contDiff.contDiffAt.comp x
      ((hn.contDiffAt (ho.mem_nhds (hs hx))).of_le (by simp))).mul (h x hx)
  obtain ⟨H,L,hL,hH⟩ := extend_density D (coords d) ht
  refine ⟨H,L,hL,fun y hy => ?_⟩
  rw [hH _ hy,normalMatrix,← mul_assoc,cliff_sq (axes_frame d),
    D.norm_normal_of_mem_boundary hy,one_pow,one_smul,one_mul]

lemma surfaceClass.cont (hf : surfaceClass D f) : ContinuousOn f D.boundary := by
  obtain ⟨H,_,hL,hH⟩ := hf
  exact hL.continuous.continuousOn.congr hH.symm

lemma rem_congr (he : EqOn H f D.boundary) (hp : p ∈ D.boundary) :
    remainderKernel D (coords d) H p =ᶠ[ae D.surfaceMeasure] remainderKernel D (coords d) f p :=
  D.ae_mem_boundary.mono fun y hy => by simp only [remainderKernel,he hy,he hp]

lemma surfaceClass.reg (hf : surfaceClass D f) (hd : 2 ≤ d) (hp : p ∈ D.boundary) :
    Integrable (remainderKernel D (coords d) f p) D.surfaceMeasure := by
  obtain ⟨H,L,hL,hH⟩ := hf
  exact ((regularized_continuous D hd (coords d) hL).1 p).congr (rem_congr hH hp)

lemma surfaceClass.values (hf : surfaceClass D f) (hd : 2 ≤ d) :
    ContinuousOn (boundaryValue D f) D.boundary := by
  obtain ⟨H,L,hL,hH⟩ := hf
  have hc : Continuous (boundaryValue D H) :=
    ((continuous_const (y := (sphereArea d)⁻¹)).smul (regularized_continuous D hd (coords d) hL).2).add hL.continuous
  refine hc.continuousOn.congr fun y hy => ?_
  rw [boundaryValue,regularPart,boundaryValue,regularPart,integral_congr_ae (rem_congr hH hy),hH hy]

theorem principal_value (hd : 2 ≤ d) (hf : surfaceClass D f) (hp : p ∈ D.boundary) :
    Tendsto (fun r => cutLeft D r f p) (𝓝[>] 0) (𝓝 (principal D f p)) := by
  have hσ := sphereArea_pos (by omega : 0 < d)
  have hu := truncate_limit (hf.reg hd hp) hd hp
  have hh := (tendsto_const_nhds (x := (sphereArea d)⁻¹)).smul (hu.add (constant_pv hd hp (f p)))
  rw [smul_add,smul_smul,← mul_div_assoc,inv_mul_cancel₀ hσ.ne'] at hh
  refine hh.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with r hr
  have hc : ContinuousOn (fun y => leftKernel D p y * f p) (D.boundary \ {p}) := by
    have hn : ContinuousOn D.normal (D.boundary \ {p}) :=
      D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy.1
    have hs : ContinuousOn (cauchy (coords d) d p) (D.boundary \ {p}) :=
      fun _ hy => (cauchy_smooth _ hy.2).continuousAt.continuousWithinAt
    exact (hs.mul ((coords d).continuous.comp_continuousOn hn)).mul continuousOn_const
  have hi := (integrable_indicator_iff (away_meas p r)).mp
    (truncated_integrable D p (show 0 < r from hr) hc)
  rw [← integral_add (hf.reg hd hp).integrableOn hi]
  simp only [cutLeft,remainderKernel,leftKernel,normalMatrix,mul_sub,sub_add_cancel]

theorem jump_limit (hd : 2 ≤ d) (hf : surfaceClass D f) (hp : p ∈ D.boundary) :
    Tendsto (fun r => jumpLeft D r f p) (𝓝[>] 0) (𝓝 (boundaryValue D f p)) := by
  have he : boundaryValue D f p = (1/2:ℝ) • f p + principal D f p := by
    rw [boundaryValue,principal,add_left_comm,← add_smul]
    norm_num
  rw [he]
  exact tendsto_const_nhds.add (principal_value hd hf hp)


end Szego.Geometry.Jump
