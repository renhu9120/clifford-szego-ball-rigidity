import SzegoDomain.Plemelj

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

open NT

lemma actual_layer {u : OperatorWall D} (hu : f =ᶠ[ae D.surfaceMeasure] u) (x : V) :
    cauchyAt D f x = cauchyExtension D (coords d) u x := by
  unfold cauchyAt rawCauchy cauchyExtension layer
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [hu] with y hy
  rw [hy,normalWeight,normalMatrix,mul_assoc,smul_mul_assoc,mul_smul_comm]

lemma regular_limit (hd : 2 ≤ d) (hf : surfaceClass D f) (hp : p ∈ D.boundary) :
    Tendsto (cauchyAt D f) (𝓝[D.inner] p) (𝓝 (boundaryValue D f p)) := by
  have hh := (plemelj hd hf hp).2.1
  rw [principal,add_assoc,← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul] at hh
  exact hh

theorem regular_hardy (hd : 2 ≤ d) (hf : surfaceClass D f)
    (u : OperatorWall D) (he : f =ᶠ[ae D.surfaceMeasure] u)
    (v : OperatorWall D) (hv : boundaryValue D f =ᶠ[ae D.surfaceMeasure] v) :
    HardyPair D (cauchyExtension D (coords d) u) v := by
  refine ⟨⟨2,by norm_num,?_,?_⟩,?_⟩
  · obtain ⟨H,L,hL,h⟩ := hf
    have hc : Continuous (regularPart D H) :=
      (continuous_const (y := (sphereArea d)⁻¹)).smul (regularized_continuous D hd _ hL).2
    obtain ⟨M,hM⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
      (hc.add hL.continuous).continuousOn
    refine ⟨_,memLp_const M,Eventually.of_forall fun y x hx => ?_⟩
    rw [← actual_layer he,cauchy_remainder hd hL h (show x ∉ D.boundary from
      (show D.ρ x < 0 from hx.1).ne),ite_eq_left hx.1]
    exact hM _ (subset_closure hx.1)
  · filter_upwards [D.ae_mem_boundary,hv] with y hy hz
    rw [← hz,← show cauchyAt D f = cauchyExtension D (coords d) u from funext (actual_layer he)]
    exact (regular_limit hd hf hy).mono_left (cone_inside _ _ _)
  · intro y hy
    have hh := extension_regular D (by omega) (axes_frame d) u hy
    exact ⟨hh.1.of_le (by simp),hh.2⟩

lemma smooth_trace_fixed (hd : 2 ≤ d) (hf : surfaceClass D f)
    {u : OperatorWall D} (he : f =ᶠ[ae D.surfaceMeasure] u)
    (hu : u ∈ traceSpace D (coords d)) :
    boundaryValue D f =ᶠ[ae D.surfaceMeasure] u := by
  have ht := angular_trace D (by omega) ⟨u,hu⟩
  filter_upwards [D.ae_mem_boundary,ht] with p hp hh
  obtain ⟨r,hr,h⟩ := cone_nonempty D hp
  have hv := (regular_limit hd hf hp).mono_left (cone_inside D p r)
  rw [show cauchyAt D f = cauchyExtension D (coords d) u from funext (actual_layer he)] at hv
  exact tendsto_nhds_unique hv (hh r hr)


end Szego.Geometry.Jump
