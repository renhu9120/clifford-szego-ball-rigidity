import SzegoDomain.ComplexPlaneInverse

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

lemma inverse_on {F : E → Cl 1}
    (hs : ContDiffOn ℝ ∞ F (closure Ω.inner))
    (hu : ∀ x ∈ closure Ω.inner, F x ≠ 0) :
    ContDiffOn ℝ ∞ (Ring.inverse ∘ F) (closure Ω.inner) := by
  have : CompleteSpace (Cl 1) := FiniteDimensional.completeSpace ℝ (Cl 1)
  intro y hy
  have hm := unit_iff _ |>.mpr (hu y hy)
  have hi := contDiffAt_ringInverse ℝ (n := ∞) hm.unit
  rw [hm.unit_spec] at hi
  exact hi.comp_contDiffWithinAt y (hs y hy)

lemma delta_smooth (p : E) : ContDiff ℝ ∞ (delta p) :=
  (regPara 1).contDiff.comp (contDiff_id.sub contDiff_const)

lemma divisor_smooth (hp : p ∈ Ω.inner) :
    ContDiffOn ℝ ∞ (divisor hp) (closure Ω.inner) :=
  contDiffOn_const.sub ((delta_smooth p).contDiffOn.mul (regular_smooth hp))

lemma ZeroFree.smooth (h : ZeroFree hp) :
    ContDiffOn ℝ ∞ (leftInv hp) (closure Ω.inner) ∧
    ContDiffOn ℝ ∞ (rightInv hp) (closure Ω.inner) :=
  ⟨inverse_on (kernel_regularity (n := 1) (by decide) hp) h.1,
    (delta_smooth p).contDiffOn.mul (inverse_on (divisor_smooth hp) (fun _ hx => h.divisor_ne hx))⟩

lemma ZeroFree.bounded (h : ZeroFree hp) :
    ∃ C : ℝ, 0 < C ∧ ∀ x ∈ closure Ω.inner, ‖leftInv hp x‖ ≤ C ∧ ‖rightInv hp x‖ ≤ C := by
  obtain ⟨A,hA⟩ := Ω.isCompact_closure_inner.exists_bound_of_continuousOn h.smooth.1.continuousOn
  obtain ⟨B,hB⟩ := Ω.isCompact_closure_inner.exists_bound_of_continuousOn h.smooth.2.continuousOn
  refine ⟨|A|+|B|+1,by positivity,fun y hy => ?_⟩
  exact ⟨(hA y hy).trans (by linarith [le_abs_self A,abs_nonneg B]),
    (hB y hy).trans (by linarith [le_abs_self B,abs_nonneg A])⟩

lemma value_leftInv (hp : p ∈ Ω.inner) :
    value (leftInv hp) = fun z => (S hp z)⁻¹ := by
  funext z
  rw [value_apply,leftInv,Function.comp_apply,number_inv]
  rfl

lemma value_rightInv (hp : p ∈ Ω.inner) :
    value (rightInv hp) = fun z => (z-point.symm p)*(den hp z)⁻¹ := by
  funext z
  rw [value_apply,rightInv,map_mul,number_inv,divisor_number,delta_number,
    LinearIsometryEquiv.symm_apply_apply]

lemma ZeroFree.hol (h : ZeroFree hp) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (value (leftInv hp)) z ∧
      DifferentiableAt ℂ (value (rightInv hp)) z := by
  have hu : point z ∈ closure Ω.inner := subset_closure hz
  have hs : S hp z ≠ 0 :=
    (map_ne_zero_iff number number.injective).mpr (h.1 _ hu)
  have hd := (map_ne_zero_iff number number.injective).mpr (h.divisor_ne hu)
  rw [divisor_number,LinearIsometryEquiv.symm_apply_apply] at hd
  rw [value_leftInv,value_rightInv]
  exact ⟨(szego_hol hp hz).fun_inv hs,
    (differentiableAt_id.sub_const _).mul ((den_hol hp hz).fun_inv hd)⟩

lemma mono_at {F : E → Cl 1} (hs : ContDiffOn ℝ ∞ F (closure Ω.inner))
    (hx : x ∈ Ω.inner)
    (hf : DifferentiableAt ℂ (value F) (point.symm x)) :
    equation .left F x := by
  have hm : DifferentiableAt ℝ F (point (point.symm x)) := by
    rw [LinearIsometryEquiv.apply_symm_apply]
    exact (hs.contDiffAt (mem_of_superset (Ω.isOpen_inner.mem_nhds hx)
      subset_closure)).differentiableAt (by simp)
  simpa only [LinearIsometryEquiv.apply_symm_apply] using
    (differentiable_value_iff .left hm).mp hf

lemma ZeroFree.mono (h : ZeroFree hp) (hx : x ∈ Ω.inner) :
    equation .left (leftInv hp) x ∧ equation .left (rightInv hp) x := by
  have hu : point.symm x ∈ domain Ω := by
    rwa [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]
  exact ⟨mono_at h.smooth.1 hx (h.hol hu).1,mono_at h.smooth.2 hx (h.hol hu).2⟩


end Szego.Geometry.Para.Plane
