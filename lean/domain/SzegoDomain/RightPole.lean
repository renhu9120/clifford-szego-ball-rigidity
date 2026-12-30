import SzegoDomain.Garabedian

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma rightField_inner (D : SmoothDomain d) (j : Fin d) (h : OperatorWall D)
    {x : V} (hx : x ∈ D.inner) :
    ContDiffAt ℝ ∞ (rightField D j h) x ∧
    rightD (axes d) (paraGenerator j) (rightField D j h) x = 0 := by
  let f := cauchyExtension D (coords d) (turn D j h)
  obtain ⟨hc,hl⟩ := extension_regular D (Nat.zero_lt_of_lt j.isLt) (axes_frame d) (turn D j h) hx
  have hs : ContDiffAt ℝ ∞ (rightField D j h) x :=
    (rotate j).contDiff.contDiffAt.comp x hc
  refine ⟨hs,(rotate_dirac_iff j (hs.differentiableAt (by simp))).mp ?_⟩
  rw [show rotate j ∘ rightField D j h = f from funext fun _ => rotate_twice _ _]
  exact hl

lemma fundamental_right (j : Fin d) {a x : V} (hx : x ≠ a) :
    ContDiffAt ℝ ∞ (fundamental d j a) x ∧
      rightD (axes d) (paraGenerator j) (fundamental d j a) x = 0 := by
  let L := (sphereArea d)⁻¹ • (ContinuousLinearMap.mul ℝ (Ops d)).flip (gamma j)
  have he : fundamental d j a = L ∘ cauchy (coords d) d a := rfl
  rw [he]
  have h := cauchy_smooth (coords d) hx
  refine ⟨L.contDiff.contDiffAt.comp _ h,?_⟩
  have hpd (v : V) := Para.pd_map L (h.differentiableAt (by simp)) v
  have hh (v : V) :
      L (pd v (cauchy (coords d) d a) x) * (gamma j * coords d v) =
      (sphereArea d)⁻¹ • (pd v (cauchy (coords d) d a) x * coords d v) := by
    change ((sphereArea d)⁻¹ • (pd v _ x * gamma j)) * _ = _
    rw [smul_mul_assoc,mul_assoc,← mul_assoc (gamma j) (gamma j),gamma_sq,one_mul]
  unfold rightD
  simp only [hpd,paraGenerator]
  have hm := cauchy_right (axes_frame d) (Nat.zero_lt_of_lt j.isLt) hx
  have e := congrArg ((sphereArea d)⁻¹ • ·) hm
  rw [rightD,Finset.smul_sum,smul_zero] at e
  refine Eq.trans (Finset.sum_congr rfl fun i _ => ?_) e
  simpa only [coords_axis,Function.comp_apply] using hh (axes d i)

theorem garabedian_right (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    {x : V} (hx : x ∈ D.inner) (hne : x ≠ a) :
    rightD (axes d) (paraGenerator j) (garabedian D j ha) x = 0 := by
  obtain ⟨hf,hl⟩ := fundamental_right j hne
  obtain ⟨hg,hr⟩ := rightField_inner D j (regularRightTrace D j ha) hx
  have hd := ((hf.differentiableAt (by simp)).hasFDerivAt.fun_sub
    (hg.differentiableAt (by simp)).hasFDerivAt).fderiv
  have he : rightD (axes d) (paraGenerator j) (garabedian D j ha) x =
      rightD (axes d) (paraGenerator j) (fundamental d j a) x -
      rightD (axes d) (paraGenerator j) (rightField D j (regularRightTrace D j ha)) x := by
    unfold garabedian rightD pd
    rw [hd]
    simp only [sub_apply,sub_mul,Finset.sum_sub_distrib]
  rw [he,hl,hr,sub_self]

end Szego.Geometry
