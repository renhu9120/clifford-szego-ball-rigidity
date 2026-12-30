import SzegoDomain.EulerProduct

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open NT Euler

def regPara (n : ℕ) : Space (n+1) →L[ℝ] Cl n :=
  (decode n).comp (((ContinuousLinearMap.mul ℝ (Ops (n+1))) (gamma 0)).comp (coords (n+1)))

lemma regPara_eq (y : W) : regPara n y = paraElement y := by
  change decode n (paravector 0 y) = _
  rw [← represent_para]
  exact decode_encode _

lemma toLeft_mul (u v : Cl n) : toLeft .right n (u*v) =
    toLeft .right n v * toLeft .right n u := by
  simp only [toLeft,ContinuousLinearMap.comp_apply,encode_mul,rotate_apply,transpose_mul,
    mul_assoc,← mul_assoc (gamma 0) (gamma 0),gamma_sq,one_mul]

lemma toLeft_pos (z : W) (c : ℝ) :
    toLeft .right n (c • paraElement z) = c • (gamma 0 * coords (n+1) z) := by
  rw [map_smul,toLeft,ContinuousLinearMap.comp_apply,encode_apply,represent_para,
    rotate_apply,paravector,transpose_mul,transpose_coord,transpose_gamma,
    mul_assoc,mul_assoc,gamma_sq,mul_one]

lemma rotate_radial {G : W → Cl n} {x : W} (hg : DifferentiableAt ℝ G x)
    {c : ℝ} (hc : c ≠ 0)
    (h : equation .right (fun y => G y * (c • paraElement (y-a))) x) :
    leftD (axes (n+1)) (coords (n+1) ∘ axes (n+1))
      (fun y => gamma 0 * (coords (n+1) (y-a) * toLeft .right n (G y))) x = 0 := by
  let F := fun y => gamma 0 * (coords (n+1) (y-a) * toLeft .right n (G y))
  have hs : DifferentiableAt ℝ (fun y => G y * (c • paraElement (y-a))) x := by
    simp_rw [← regPara_eq]
    exact hg.mul (((regPara n).differentiableAt.comp x
      (differentiableAt_id.sub_const a)).const_smul c)
  have hp := (equation_iff .right hs).mp h
  have he : toLeft .right n ∘ (fun y => G y * (c • paraElement (y-a))) = c • F := by
    funext y
    rw [Function.comp_apply,toLeft_mul,toLeft_pos,smul_mul_assoc,mul_assoc]
    rfl
  have hd : DifferentiableAt ℝ F x :=
    ((((coords (n+1)).differentiableAt.comp x (differentiableAt_id.sub_const a)).mul
      ((toLeft .right n).differentiableAt.comp x hg)).const_mul _)
  have h1 (v : W) : pd v (c • F) x = c • pd v F x :=
    DFunLike.congr_fun (hd.hasFDerivAt.const_smul c).fderiv v
  rw [he] at hp
  simp only [leftD,h1,mul_smul_comm,← Finset.smul_sum] at hp
  exact (smul_eq_zero.mp hp).resolve_left hc

theorem right_product_zero (hn : 1 < n) (hc : IsPreconnected D.inner)
    (ha : a ∈ D.inner) {G : W → Cl n} (hg : ∀ x ∈ D.inner, DifferentiableAt ℝ G x)
    (hm : ∀ x ∈ D.inner, equation .right G x)
    (han : AnalyticOnNhd ℝ (toLeft .right n ∘ G) D.inner)
    {c : ℝ} (h0 : c ≠ 0)
    (h : ∀ x ∈ D.inner, equation .right (fun y => G y * (c • paraElement (y-a))) x) :
    EqOn G (fun _ => 0) D.inner := by
  let T := toLeft .right n
  let R := ((ContinuousLinearMap.mul ℝ (Ops (n+1))) (gamma 0)).comp (coords (n+1))
  have hr : R (axes (n+1) 0) = 1 := by
    change gamma 0 * coords (n+1) (axes (n+1) 0) = 1
    rw [coords_axis,gamma_sq]
  have he : Equation a (axes (n+1) 0) R ((((n+1:ℕ):ℝ)-2)/2) (T ∘ G) (fun _ => 0) := by
    filter_upwards [D.isOpen_inner.mem_nhds ha] with x hx
    have hp := rotate_radial (hg x hx) h0 (h x hx)
    rw [← coords_axis (0 : Fin (n+1))] at hp
    have he := euler_at (axes_frame _) (T.differentiableAt.comp x (hg x hx))
      ((equation_iff .right (hg x hx)).mp (hm x hx)) 0 hp
    rw [coords_axis] at he
    exact he
  have ht : 0 < (((n+1:ℕ):ℝ)-2)/2 := by
    have : (2:ℝ) < (n+1:ℕ) := by exact_mod_cast (show 2 < n+1 by omega)
    linarith
  have hh := he.rigid hr ht hc ha han
  intro x hx
  apply toLeft_injective .right
  exact (hh hx).trans (map_zero T).symm

end Para
end Szego.Geometry
