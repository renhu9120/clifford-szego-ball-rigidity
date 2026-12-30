import SzegoDomain.FundamentalTest

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

/-- Distributional uniqueness of a surface layer, valid for L¹ densities. -/
theorem layer_injective (D : SmoothDomain d) (hd : 0 < d) {B : V → Ops d}
    (hi : Integrable B D.surfaceMeasure)
    (hz : ∀ x ∉ D.boundary, layer D (coords d) B x = 0) :
    ∀ᵐ y ∂D.surfaceMeasure, B y = 0 := by
  apply ae_eq_zero_of_integral_contDiff_smul_eq_zero hi.locallyIntegrable
  intro ψ hs hc
  let f := fun x y => testGradient ψ x * cauchy (coords d) d x y * B y
  have hint : Integrable (Function.uncurry f) (volume.prod D.surfaceMeasure) :=
    ambient_pair_int D hd (testGradient_cont hs) (testGradient_compact hc) hi
  have h₁ : (∫ x, ∫ y, f x y ∂D.surfaceMeasure) = 0 := by
    apply integral_eq_zero_of_ae
    filter_upwards [D.ae_notMem_boundary] with x hx
    have hm : Integrable (fun y => cauchy (coords d) d x y * B y) D.surfaceMeasure :=
      (cauchy_bdd D hx).integrable_mul (memLp_one_iff_integrable.mpr hi)
    unfold f
    simp_rw [mul_assoc]
    rw [int_mul hm,show (∫ y, cauchy (coords d) d x y * B y ∂D.surfaceMeasure) = 0 from hz x hx,
      mul_zero,Pi.zero_apply]
  have h₂ (y : V) : (∫ x, f x y) = sphereArea d • (ψ y • B y) := by
    unfold f
    rw [mul_int (volume_pair_int hd hs hc y),fundamental_test hd hs hc,smul_mul_assoc,
      smul_mul_assoc,one_mul]
  rw [integral_integral_swap hint] at h₁
  simp_rw [h₂] at h₁
  rw [integral_smul] at h₁
  exact (smul_eq_zero.mp h₁).resolve_left (sphereArea_pos hd).ne'

lemma WeightMoments.density {D : SmoothDomain d} {B : V → Ops d}
    (h : WeightMoments D B) (hd : 2 < d) (hc : IsPreconnected D.inner)
    {a : V} (ha : a ∈ D.inner) :
    ∀ᵐ y ∂D.surfaceMeasure,
      B y = normalMatrix D y * ((sphereArea d)⁻¹ • layer D (coords d) B a) := by
  classical
  have hp : 0 < d := by omega
  let c := (sphereArea d)⁻¹ • layer D (coords d) B a
  let g := fun y => normalMatrix D y * c
  have hg : Integrable g D.surfaceMeasure :=
    ((normal_bounded D).integrable (by simp)).mul_const _
  have he (x) (hx : x ∉ D.boundary) :
      layer D (coords d) (fun y => B y - g y) x = 0 := by
    have hK := cauchy_bdd D hx
    have hi : Integrable (fun y => cauchy (coords d) d x y * B y) D.surfaceMeasure :=
      hK.integrable_mul (memLp_one_iff_integrable.mpr h.base.1)
    have hj : Integrable (fun y => cauchy (coords d) d x y * g y) D.surfaceMeasure :=
      hK.integrable_mul (memLp_one_iff_integrable.mpr hg)
    obtain ⟨hi',hm⟩ := clifford_flux D hp (axes_frame d) hx
    have heq : layer D (coords d) g x =
        (if x ∈ D.inner then sphereArea d else 0) • c := by
      unfold layer g normalMatrix
      simp_rw [← mul_assoc]
      rw [mul_int hi',hm,smul_mul_assoc,one_mul]
    unfold layer
    simp_rw [mul_sub]
    rw [integral_sub hi hj]
    change layer D (coords d) B x - layer D (coords d) g x = 0
    rw [heq]
    by_cases hin : x ∈ D.inner
    · obtain ⟨u,hu⟩ := h.constant_inside hd hc
      unfold c
      rw [ite_eq_left hin,hu x hin,hu a ha,smul_smul,mul_inv_cancel₀ (sphereArea_pos hp).ne',
        one_smul,sub_self]
    · have hx' : x ∉ closure D.inner := fun hx' => hx (by
        rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hx',hin⟩)
      rw [ite_eq_right hin,zero_smul,h.outside_zero hp hx',sub_self]
  have hi : Integrable (fun y => B y - g y) D.surfaceMeasure := h.base.1.sub hg
  exact (layer_injective D hp hi he).mono fun y hy => sub_eq_zero.mp hy

/-- The boundary weight is constant, obtained without a symbol calculus
or any a priori boundedness assumption on the reproducing kernel. -/
theorem constant_weight (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} {ha : a ∈ D.inner} (ho : Unweighted D ha) :
    ∃ Q : Ops (n+1), ∀ᵐ y ∂D.surfaceMeasure,
      (szegoTrace D ha).val y * Model.trans (n+1) ((szegoTrace D ha).val y) = Q := by
  have hd : 2 < n+1 := by omega
  have h := weight_identity D hd.le ho
  let B := weightedNormal D ha
  let L := layer D (coords (n+1)) B a
  let R := rightLayer D B a
  have hr (y : W) : R * normalMatrix D y = normalMatrix D y * L :=
    h.relate (Nat.succ_pos _) (show a ∉ D.boundary from (show D.ρ a < 0 from ha).ne) (D.normal y)
  refine ⟨(sphereArea (n+1))⁻¹ • R,?_⟩
  filter_upwards [h.density hd hc ha,D.ae_mem_boundary] with y hy hb
  have hs : normalMatrix D y * normalMatrix D y = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame _),D.norm_normal_of_mem_boundary hb,one_pow,one_smul]
  have eq := congrArg (· * normalMatrix D y) hy
  unfold weightedNormal at eq
  change _ * normalMatrix D y * normalMatrix D y =
    normalMatrix D y * ((sphereArea (n+1))⁻¹ • L) * normalMatrix D y at eq
  rwa [mul_assoc _ (normalMatrix D y) (normalMatrix D y),hs,mul_one,
    mul_smul_comm,← hr y,smul_mul_assoc,mul_assoc,hs,mul_one] at eq

end Para
end Szego.Geometry
