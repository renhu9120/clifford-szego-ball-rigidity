import SzegoDomain.Surface
import Szego.Euclidean

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

def kernelPair (X : V →L[ℝ] A) (p : V × V) := cauchy X d p.1 p.2

lemma kernelPair_smooth (X : V →L[ℝ] A) {p : V × V} (h : p.1 ≠ p.2) :
    ContDiffAt ℝ ∞ (kernelPair X) p := by
  have hs : ContDiffAt ℝ ∞ (fun q : V × V => q.2-q.1) p :=
    contDiffAt_snd.sub contDiffAt_fst
  have hn := sub_ne_zero.mpr h.symm
  exact (((hs.norm ℝ hn).pow d).inv (pow_ne_zero d (norm_ne_zero_iff.mpr hn))).smul
    (X.contDiff.contDiffAt.comp p hs)

def attach (X : V →L[ℝ] A) : A →L[ℝ] V →L[ℝ] A :=
  ((ContinuousLinearMap.compL ℝ V A A).flip X).comp (ContinuousLinearMap.mul ℝ A)

lemma cauchy_smooth (X : V →L[ℝ] A) {z y : V} (hy : y ≠ z) :
    ContDiffAt ℝ ∞ (cauchy X d z) y :=
  (kernelPair_smooth X (p := (z,y)) hy.symm).comp y
    (contDiffAt_const.prodMk contDiffAt_id)

lemma attach_div (fr : Szego.Frame (axes d) X) (hd : 0 < d) {z y : V} (hy : y ≠ z) :
    ballDiv (attach X ∘ cauchy X d z) y = 0 := by
  unfold ballDiv
  rw [((attach X).hasFDerivAt.comp y (cauchy_deriv hd hy X).1.hasFDerivAt).fderiv]
  have h := cauchy_right fr hd hy
  simp only [rightD, pd, axes, EuclideanSpace.basisFun_apply, Function.comp_apply] at h
  exact h

lemma attach_sphere [CompleteSpace A] (fr : Szego.Frame (axes d) X) (hd : 0 < d)
    (z : V) {r : ℝ} (hr : 0 < r) :
    sphereFlux (fun u => attach X (cauchy X d z (z+u))) r = sphereArea d • (1 : A) := by
  have h (w : unitSphere d) :
      r^(d-1) • (cauchy X d z (z + r • (w : V)) * X w) = 1 := by
    rw [cauchy,add_sub_cancel_left,norm_smul_coe_unitSphere hr.le, map_smul,
      smul_mul_assoc,smul_mul_assoc,cliff_sq fr,norm_coe_unitSphere,one_pow,one_smul,
      smul_smul,smul_smul]
    have hpow : r^(d-1)*r = r^d := by rw [← pow_succ, Nat.sub_add_cancel hd]
    rw [show r^(d-1) * (r^d)⁻¹*r = 1 by field_simp;linarith,one_smul]
  change (∫ w : unitSphere d, r^(d-1) • (cauchy X d z (z+r • (w : V)) * X w)
    ∂sphereMeasure d) = _
  simp_rw [h]
  rw [integral_const]

open scoped Classical
/-- Full Clifford flux on both sides of the entire boundary. -/
theorem clifford_flux [CompleteSpace A] (D : SmoothDomain d) (hd : 0 < d)
    (fr : Szego.Frame (axes d) X) {z : V} (hz : z ∉ D.boundary) :
    Integrable (fun y => cauchy X d z y * X (D.normal y)) D.surfaceMeasure ∧
    (∫ y, cauchy X d z y * X (D.normal y) ∂D.surfaceMeasure) =
      (if z ∈ D.inner then sphereArea d else 0) • (1 : A) := by
  classical
  let J := attach X ∘ cauchy X d z
  have hc (y : V) (hy : y ≠ z) : ContDiffAt ℝ 1 J y :=
    ((attach X).contDiff.contDiffAt.comp y (cauchy_smooth X hy)).of_le (by simp)
  have he : ContinuousOn (fun y => J y (D.normal y)) D.boundary :=
    (show ContinuousOn J D.boundary from fun y hy =>
      (hc y (fun h => hz (h ▸ hy))).continuousAt.continuousWithinAt).clm_apply
        (D.continuousOn_normal.mono fun x hx => D.gradient_ne_zero x hx)
  refine ⟨D.integrable_of_continuousOn he,?_⟩
  change (∫ y, J y (D.normal y) ∂D.surfaceMeasure) = _
  by_cases h : z ∈ D.inner
  · obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds h)
    rw [ite_eq_left h,excision D hd hr hb hc (fun _ hn => attach_div fr hd hn)]
    exact attach_sphere fr hd z hr
  · have hn : z ∉ closure D.inner := by
      intro hcl
      exact hz (by rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hcl,h⟩)
    have sub : {y | D.ρ y ≤ 0} ⊆ ({z}ᶜ : Set V) := by
      rw [← D.closure_inner]
      exact fun y hy hyz => hn ((show y = z from hyz) ▸ hy)
    have cs : ContDiffOn ℝ 1 J ({z}ᶜ : Set V) :=
      fun _ hy => (hc _ hy).contDiffWithinAt
    rw [ite_eq_right h,zero_smul, ← integral_inner_ballDiv D isOpen_compl_singleton sub cs]
    have eq : EqOn (ballDiv J) (fun _ => 0) D.inner :=
      fun y hy => attach_div fr hd (fun h' => h (h' ▸ hy))
    rw [setIntegral_congr_fun D.isOpen_inner.measurableSet eq,integral_zero]

end Szego.Geometry
