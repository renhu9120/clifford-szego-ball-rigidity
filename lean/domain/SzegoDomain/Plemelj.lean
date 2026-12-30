import SzegoDomain.PrincipalSmooth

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

open scoped Classical

def cauchyAt (D : SmoothDomain d) (f : V → Ops d) (x : V) :=
  (sphereArea d)⁻¹ • rawCauchy D f x

lemma cauchy_remainder (hd : 2 ≤ d) (hL : LipschitzWith L H) (he : EqOn H f D.boundary)
    (hx : x ∉ D.boundary) :
    cauchyAt D f x = regularPart D H x + if x ∈ D.inner then H x else 0 := by
  have hh : surfaceClass D f := ⟨H,L,hL,he⟩
  let g := fun y => normalMatrix D y * f y
  have hc : ContinuousOn g D.boundary :=
    ((coords d).continuous.comp_continuousOn (D.continuousOn_normal.mono
      fun _ hy => D.gradient_ne_zero _ hy)).mul hh.cont
  have hg (y) (hy : y ∈ D.boundary) : H y = coords d (D.normal y) * g y := by
    unfold g normalMatrix
    rw [← mul_assoc,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,
      one_pow,one_smul,one_mul,he hy]
  have hq : rawCauchy D f x = layer D (coords d) g x := by
    simp only [layer,g,rawCauchy,normalMatrix,mul_assoc]
  rw [cauchyAt,regularPart,hq,remainder_off D (by omega) (axes_frame d) hc hg hx,smul_sub]
  split
  · rw [inv_smul_smul₀ (sphereArea_pos (by omega : 0 < d)).ne',sub_add_cancel]
  · rw [zero_smul,smul_zero,sub_zero,add_zero]

theorem plemelj (hd : 2 ≤ d) (hf : surfaceClass D f) (hp : p ∈ D.boundary) :
    Tendsto (fun t => cutLeft D t f p) (𝓝[>] 0) (𝓝 (principal D f p)) ∧
    Tendsto (cauchyAt D f) (𝓝[D.inner] p) (𝓝 (principal D f p + (1/2:ℝ) • f p)) ∧
    Tendsto (cauchyAt D f) (𝓝[D.outer] p) (𝓝 (principal D f p - (1/2:ℝ) • f p)) := by
  refine ⟨principal_value hd hf hp,?_⟩
  obtain ⟨H,L,hL,he⟩ := hf
  have hc : Continuous (regularPart D H) :=
    (continuous_const (y := (sphereArea d)⁻¹)).smul (regularized_continuous D hd _ hL).2
  have hh : regularPart D H p = regularPart D f p :=
    congrArg ((sphereArea d)⁻¹ • ·) (integral_congr_ae (rem_congr he hp))
  rw [principal,← hh,← he hp,add_assoc,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,
    one_smul,add_sub_cancel_right]
  constructor
  · apply ((hc.add hL.continuous).continuousWithinAt (s := D.inner) (x := p)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hn : x ∉ D.boundary := (show D.ρ x < 0 from hx).ne
    rw [cauchy_remainder hd hL he hn,ite_eq_left hx];rfl
  · apply (hc.continuousWithinAt (s := D.outer) (x := p)).tendsto.congr'
    filter_upwards [self_mem_nhdsWithin] with x hx
    have hz : 0 < D.ρ x := hx
    have hn : x ∉ D.boundary := hz.ne'
    rw [cauchy_remainder hd hL he hn,ite_eq_right (show x ∉ D.inner from hz.not_gt),add_zero]


end Szego.Geometry.Jump
