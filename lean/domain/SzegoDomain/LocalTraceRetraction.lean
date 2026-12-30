import SzegoDomain.LocalTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry
open Szego.Model KS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p : Space d}

namespace LocalTrace

lemma inverse_neighbourhood {F : V → V} (hF : ContDiff ℝ ∞ F)
    (h : HasStrictFDerivAt F (ContinuousLinearEquiv.refl ℝ V : V →L[ℝ] V) p) :
    ∀ᶠ z in 𝓝 (F p), ContDiffAt ℝ ∞ (h.localInverse F _ p) z := by
  let e := h.toOpenPartialHomeomorph F
  have hp : F p ∈ e.target := h.image_mem_toOpenPartialHomeomorph_target
  have he : e.symm (F p) = p := h.localInverse_apply_image
  have hc := (hF.continuous_fderiv (by simp)).continuousAt.comp (e.continuousAt_symm hp)
  have ho : IsOpen (range (ContinuousLinearEquiv.toContinuousLinearMap :
      (V ≃L[ℝ] V) → (V →L[ℝ] V))) := ContinuousLinearEquiv.isOpen
  have hm : fderiv ℝ F (e.symm (F p)) ∈ range (ContinuousLinearEquiv.toContinuousLinearMap :
      (V ≃L[ℝ] V) → (V →L[ℝ] V)) := by
    rw [he]
    exact ⟨_,h.hasFDerivAt.fderiv.symm⟩
  filter_upwards [e.open_target.mem_nhds hp,hc.eventually (ho.mem_nhds hm)] with z hz h₁
  obtain ⟨L,hL⟩ := h₁
  have hd : HasFDerivAt F L.toContinuousLinearMap (e.symm z) := by
    rw [hL];exact (hF.differentiable (by simp) _).hasFDerivAt
  exact e.contDiffAt_symm hz hd hF.contDiffAt

/-- A local retraction with a common open set of smoothness for all orders. -/
lemma open_retraction (hp : p ∈ D.boundary) :
    ∃ (U : Set V) (R : V → V), p ∈ U ∧ IsOpen U ∧ ContDiffOn ℝ ∞ R U ∧
      MapsTo R U D.boundary ∧ EqOn R id (U ∩ D.boundary) := by
  let L := fderiv ℝ D.ρ p
  let v := (‖gradient D.ρ p‖^2)⁻¹ • gradient D.ρ p
  have hv : L v = 1 := by
    have hn := norm_ne_zero_iff.mpr (D.gradient_ne_zero _ hp)
    unfold v L
    rw [map_smul,← inner_gradient_left,real_inner_self_eq_norm_sq,smul_eq_mul,
      inv_mul_cancel₀ (pow_ne_zero 2 hn)]
  let F := fun x => x + (D.ρ x - L (x-p)) • v
  let P := fun x => x - L (x-p) • v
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
  have hP : ContDiff ℝ ∞ P :=
    contDiff_id.sub ((L.contDiff.comp (contDiff_id.sub contDiff_const)).smul (contDiff_const (c := v)))
  have h0 (x) (hx : x ∈ D.boundary) : P x = F x := by
    simp only [P,F,show D.ρ x = 0 from hx,zero_add,neg_smul,sub_eq_add_neg]
  have hs := hF.contDiffAt.hasStrictFDerivAt hd (by simp)
  let G := hs.localInverse F _ p
  have hu : Tendsto P (𝓝 p) (𝓝 (F p)) := (h0 p hp) ▸ hP.continuous.continuousAt
  have hw : ∀ᶠ x in 𝓝 p, ContDiffAt ℝ ∞ G (P x) ∧ F (G (P x)) = P x ∧ G (F x) = x :=
    (hu.eventually (inverse_neighbourhood hF hs)).and
      ((hu.eventually hs.eventually_right_inverse).and hs.eventually_left_inverse)
  obtain ⟨U,hU,ho,hy⟩ := _root_.mem_nhds_iff.mp hw
  refine ⟨U,G ∘ P,hy,ho,fun y h => ((hU h).1.comp y hP.contDiffAt).contDiffWithinAt,?_,?_⟩
  · intro y h
    change D.ρ (G (P y)) = 0
    have he : L (F (G (P y))-p) = D.ρ (G (P y)) := by
      unfold F
      rw [map_sub,map_add,map_smul,hv,smul_eq_mul,mul_one,map_sub];ring
    rw [← he,(hU h).2.1]
    unfold P
    rw [map_sub,map_sub,map_smul,hv,smul_eq_mul,mul_one,map_sub];ring
  · intro y h
    rw [Function.comp_apply,h0 y h.2]
    exact (hU h.1).2.2

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E] {f : Space d → E}

theorem iff_contDiffOn : LocalTrace D f ↔ ContDiffOn ℝ ∞ f D.boundary := by
  constructor
  · intro hf
    obtain ⟨F,hF,he⟩ := hf.extend
    exact hF.contDiffOn.congr (fun _ hx => (he hx).symm)
  · intro h p hp
    obtain ⟨U,R,hp',ho,hR,hm,he⟩ := open_retraction hp
    exact ⟨U,f ∘ R,hp',ho,h.comp hR hm,fun _ hx => congrArg f (he hx)⟩

end LocalTrace

end Szego.Geometry
