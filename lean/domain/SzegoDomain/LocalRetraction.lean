import SzegoDomain.SmoothApproximation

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

theorem flatten_chart (D : SmoothDomain d) {p : V} (hp : p ∈ D.boundary) :
    ∃ (F G : V → V) (L : V →L[ℝ] ℝ) (v : V),
      ContDiff ℝ ∞ F ∧ ContDiffAt ℝ ∞ G (F p) ∧
      (∀ᶠ x in 𝓝 p, G (F x) = x) ∧ (∀ᶠ z in 𝓝 (F p), F (G z) = z) ∧
      (∀ x, L (F x - p) = D.ρ x) ∧ L v = 1 ∧
      ∀ x ∈ D.boundary, x - L (x-p) • v = F x := by
  let L := fderiv ℝ D.ρ p
  let v := (‖gradient D.ρ p‖^2)⁻¹ • gradient D.ρ p
  have hv : L v = 1 := by
    have hg := norm_ne_zero_iff.mpr (D.gradient_ne_zero _ hp)
    unfold v L
    rw [map_smul,← inner_gradient_left,real_inner_self_eq_norm_sq,smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 hg)]
  let F := fun x => x + (D.ρ x - L (x-p)) • v
  have hF : ContDiff ℝ ∞ F :=
    contDiff_id.add ((D.contDiff.sub (L.contDiff.comp
      (contDiff_id.sub contDiff_const))).smul (contDiff_const (c := v)))
  have hd : HasFDerivAt F (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) p := by
    have he : HasFDerivAt (fun x => L (x-p)) L p :=
      L.hasFDerivAt.comp p ((hasFDerivAt_id (𝕜 := ℝ) p).sub_const p)
    have hi : HasFDerivAt D.ρ L p := (D.contDiff.differentiable (by simp) p).hasFDerivAt
    have hj := (hasFDerivAt_id (𝕜 := ℝ) p).fun_add ((hi.fun_sub he).smul_const v)
    rw [sub_self] at hj
    have hz : (0 : V →L[ℝ] ℝ).smulRight v = 0 := by ext; simp
    rw [hz,add_zero] at hj
    exact hj
  have hs := hF.contDiffAt.hasStrictFDerivAt hd (by simp)
  let G := hs.localInverse F _ p
  have hg : ContDiffAt ℝ ∞ G (F p) := by
    let e := hs.toOpenPartialHomeomorph F
    have he : e.symm (F p) = p := hs.localInverse_apply_image
    exact e.contDiffAt_symm (f₀' := ContinuousLinearEquiv.refl ℝ V)
      hs.image_mem_toOpenPartialHomeomorph_target (by rw [he];exact hd) (by rw [he];exact hF.contDiffAt)
  refine ⟨F,G,L,v,hF,hg,hs.eventually_left_inverse,hs.eventually_right_inverse,?_,hv,?_⟩
  · intro y
    unfold F
    rw [map_sub,map_add,map_smul,hv,smul_eq_mul,mul_one,map_sub]
    ring
  · intro x hx
    simp only [F,show D.ρ x = 0 from hx,zero_add,neg_smul,sub_eq_add_neg]

theorem local_retraction (D : SmoothDomain d) {p : V} (hp : p ∈ D.boundary) :
    ∃ R : V → V, ContDiffAt ℝ ∞ R p ∧ (∀ᶠ x in 𝓝 p, R x ∈ D.boundary) ∧
      ∀ᶠ x in 𝓝 p, x ∈ D.boundary → R x = x := by
  obtain ⟨F,G,L,v,_,hg,hleft,hright,hl,hv,h0⟩ := flatten_chart D hp
  let P := fun x => x - L (x-p) • v
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.sub ((L.contDiff.comp (contDiff_id.sub contDiff_const)).smul (contDiff_const (c := v)))
  have hP0 (x : V) (hx : x ∈ D.boundary) : P x = F x := h0 x hx
  refine ⟨G ∘ P,(show ContDiffAt ℝ ∞ G (P p) by rw [hP0 p hp];exact hg).comp p
    hP.contDiffAt,?_,?_⟩
  · have hu : Tendsto P (𝓝 p) (𝓝 (F p)) := (hP0 p hp) ▸ hP.continuous.continuousAt
    filter_upwards [hu.eventually hright] with x hx
    change D.ρ (G (P x)) = 0
    rw [← hl,show F (G (P x)) = P x from hx]
    unfold P
    rw [map_sub,map_sub,map_smul,hv,smul_eq_mul,mul_one,map_sub]
    ring
  · filter_upwards [hleft] with x hx hy
    rw [Function.comp_apply,hP0 x hy]
    exact hx

end KS
end Szego.Geometry
