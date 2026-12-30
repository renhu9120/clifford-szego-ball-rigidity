import SzegoDomain.WeakCompactBound
import SzegoDomain.HardyPrincipal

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

open KS.Weak NT
variable {hd : 2 ≤ d}

set_option synthInstance.maxHeartbeats 120000 in
def defectMap (D : SmoothDomain d) (hd : 2 ≤ d) : OperatorWall D →L[ℝ] OperatorWall D :=
  (sphereArea d)⁻¹ • wallK D hd

def interior (D : SmoothDomain d) (hd : 2 ≤ d) : OperatorWall D →L[ℝ] OperatorWall D :=
  szegoProjection D - (defectMap D hd).comp (ContinuousLinearMap.id ℝ _ - szegoProjection D)

lemma defect_ae (hd : 2 ≤ d) (u : OperatorWall D) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => cutSkew D t u p) (𝓝[>] 0)
      (𝓝 (defectMap D hd u p)) := by
  filter_upwards [wallK_int D hd u,wallK_ae D hd u,D.ae_mem_boundary,
    Lp.coeFn_smul (sphereArea d)⁻¹ (wallK D hd u)] with p hi he hp hs
  have hh : defectMap D hd u p = (sphereArea d)⁻¹ • integralOp D 0 u p :=
    hs.trans (congrArg ((sphereArea d)⁻¹ • ·) he)
  rw [hh]
  exact tendsto_const_nhds.smul (truncate_limit hi hd hp)

lemma jump_congr (D : SmoothDomain d) (he : f =ᶠ[ae D.surfaceMeasure] g) :
    ∀ᵐ p ∂D.surfaceMeasure, ∀ r, jumpLeft D r f p = jumpLeft D r g p :=
  he.mono fun p hp r => by rw [jumpLeft,jumpLeft,hp,cutLeft_congr D r he]

lemma jump_hardy (hd : 2 ≤ d) (h : traceSpace D (coords d)) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => jumpLeft D t h.val p) (𝓝[>] 0) (𝓝 (h.val p)) := by
  filter_upwards [hardy_pv hd h] with p hp
  have hh := (tendsto_const_nhds (x := (1/2:ℝ) • h.val p)).add hp
  rw [← add_smul,show (1/2:ℝ)+1/2=1 by norm_num,one_smul] at hh
  exact hh

lemma jump_complement (hd : 2 ≤ d) (u : OperatorWall D) (hz : szegoProjection D u = 0) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => jumpLeft D t u p) (𝓝[>] 0)
      (𝓝 (-(defectMap D hd u p))) := by
  let k : traceSpace D (coords d) := ⟨normalAction D u,(orthogonal_complement D hd u).mp hz⟩
  have he : (u : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun y => normalMatrix D y * k.val y := by
    have hh := normal_ae D (normalAction D u)
    rw [normal_twice] at hh
    exact hh
  have hs (t) (p) : cutSkew D t (fun y => normalMatrix D y * k.val y) p = cutSkew D t u p := by
    unfold cutSkew
    congr 1
    apply integral_congr_ae
    filter_upwards [ae_restrict_of_ae he] with y hy
    exact congrArg (_ * ·) hy.symm
  filter_upwards [jump_hardy hd k,defect_ae hd u,jump_congr D he] with p hp hk hc
  have hh := (tendsto_const_nhds (x := normalMatrix D p)).mul
    ((tendsto_const_nhds (x := k.val p)).sub hp)
  have hv := hh.sub hk
  rw [sub_self,mul_zero,zero_sub] at hv
  refine hv.congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t ht
  have hw := jump_normal (D := D) (show 0 < t from ht) ((Lp.memLp k.val).integrable
    (by norm_num)) p
  rw [hs,← hc] at hw
  exact (eq_sub_of_add_eq hw).symm

theorem jump_ae (hd : 2 ≤ d) (u : OperatorWall D) :
    ∀ᵐ p ∂D.surfaceMeasure, Tendsto (fun t => jumpLeft D t u p) (𝓝[>] 0)
      (𝓝 (interior D hd u p)) := by
  let v := szegoProjection D u
  let w := u-v
  have he : szegoProjection D w = 0 := by
    unfold w v
    rw [map_sub,szego_fixed D (szego_mem D u),sub_self]
  filter_upwards [jump_hardy hd (projected D u),jump_complement hd w he,
    Lp.coeFn_sub u v,Lp.coeFn_sub v (defectMap D hd w)] with p hp hw hs ht
  have hh : interior D hd u p = v p - defectMap D hd w p := ht
  rw [hh,sub_eq_add_neg]
  refine (hp.add hw).congr' ?_
  filter_upwards [self_mem_nhdsWithin] with t h
  have hx := cutLeft_sub (D := D) (show 0 < t from h) ((Lp.memLp u).integrable (by norm_num))
    ((Lp.memLp v).integrable (by norm_num)) p
  change jumpLeft D t v p + jumpLeft D t w p = _
  change w p = u p - v p at hs
  have hz : cutLeft D t w = cutLeft D t ((u : V → Ops d) - (v : V → Ops d)) :=
    cutLeft_congr D t (Lp.coeFn_sub u v)
  rw [jumpLeft,jumpLeft,hs,hz,hx,smul_sub,jumpLeft];abel


end Szego.Geometry.Jump
