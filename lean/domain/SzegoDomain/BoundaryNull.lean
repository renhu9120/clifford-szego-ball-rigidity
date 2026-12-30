import SzegoDomain.WallMassLimit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {f w : Space d → ℝ}

theorem blowup_null {a : V} (ha : a ∈ D.inner)
    (hf : ∀ y ∈ D.inner, solvesLaplace f y) (hp : ∀ y ∈ D.inner, 0 ≤ f y)
    {Z : Set V} (hz : IsCompact Z)
    (he : ∀ N : ℝ, 0 < N → ∃ U : Set V, IsOpen U ∧ Z ⊆ U ∧ ∀ y ∈ U, y ∈ D.inner → N ≤ f y) :
    D.surfaceMeasure Z = 0 := by
  obtain ⟨Q,τ,hq,ht,hpos,hρ⟩ := exhaustion_levels D ha
  have hl (i) : Level D (Q i) (τ i) := ⟨hpos i,hρ i⟩
  obtain ⟨r,M,hr,hM,hm⟩ := positive_mass D hf hp
  have hbound (N : ℝ) (hN : 0 < N) : N*D.surfaceMeasure.real Z ≤ M := by
    obtain ⟨U,ho,hs,hu⟩ := he N hN
    obtain ⟨χ,hχ,hc,hone,hzero⟩ := compact_cut hz ho hs
    have h1 : D.surfaceMeasure.real Z ≤ ∫ y, χ y ∂D.surfaceMeasure := by
      have hi := D.integrable_of_continuousOn hχ.continuous.continuousOn
      have hi' := setIntegral_le_integral (s := Z) hi (Eventually.of_forall fun x => (hc x).1)
      have h : EqOn χ (fun _ => 1) Z := fun _ hx => hone _ hx
      rwa [setIntegral_congr_fun hz.measurableSet h,setIntegral_const,smul_eq_mul,mul_one] at hi'
    refine (mul_le_mul_of_nonneg_left h1 hN.le).trans ?_
    apply le_of_tendsto ((level_integrals hq ht hl hχ).const_mul N)
    filter_upwards [ht.eventually (gt_mem_nhds hr)] with i hi
    have hw (y) (hy : y ∈ (Q i).boundary) := hq.inside i (wall_closure _ hy)
    have hfc : ContinuousOn f (Q i).boundary := fun y hy =>
      (hf _ (hw y hy)).1.continuousAt.continuousWithinAt
    rw [← integral_const_mul]
    refine (integral_mono_ae (((Q i).integrable_of_continuousOn hχ.continuous.continuousOn).const_mul _)
      ((Q i).integrable_of_continuousOn hfc) ?_).trans (hm (hl i) (le_of_lt hi))
    filter_upwards [(Q i).ae_mem_boundary] with y hy
    by_cases hy' : y ∈ U
    · exact (mul_le_of_le_one_right hN.le (hc y).2).trans (hu y hy' (hw y hy))
    · rw [hzero y hy',mul_zero]
      exact hp _ (hw y hy)
  rw [← measureReal_eq_zero_iff]
  by_contra hn
  have hZ : 0 < D.surfaceMeasure.real Z := lt_of_le_of_ne measureReal_nonneg (Ne.symm hn)
  have h := hbound ((M+1)/D.surfaceMeasure.real Z) (by positivity)
  rw [div_mul_cancel₀ _ hZ.ne'] at h
  linarith

theorem HarmonicInverse.boundary_nonzero {a : V} {ha : a ∈ D.inner}
    (hi : HarmonicInverse D ha) (hd : 2 ≤ d) :
    ∀ᵐ y ∂D.surfaceMeasure, (closedKernel D ha y).det ≠ 0 := by
  have hc : ContinuousOn (detField D ha) (closure D.inner) := (closed_det D hd ha).continuousOn
  obtain ⟨B,hb⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hc
  let L := Real.log (|B|+1)
  let H := fun x => L - logDet (szegoKernel D ha) x
  have hh (x) (hx : x ∈ D.inner) : solvesLaplace H x :=
    harmonic_difference (hi.log_harmonic (by omega) hx) L
  have hp (x) (hx : x ∈ D.inner) : 0 ≤ H x := by
    have h := hb x (subset_closure hx)
    rw [detField,closed_inner D ha hx,Real.norm_eq_abs] at h
    have hl := Real.log_le_log (abs_pos.mpr (det_nonzero (hi.1 x hx)))
      (h.trans ((le_abs_self _).trans (lt_add_one _).le))
    rw [Real.log_abs] at hl
    exact sub_nonneg.mpr hl
  let Z := closure D.inner ∩ detField D ha ⁻¹' {0}
  have hz : IsCompact Z := D.isCompact_closure_inner.of_isClosed_subset
    (hc.preimage_isClosed_of_isClosed isClosed_closure isClosed_singleton) inter_subset_left
  have he (N : ℝ) (_ : 0 < N) : ∃ U : Set V, IsOpen U ∧ Z ⊆ U ∧ ∀ y ∈ U, y ∈ D.inner → N ≤ H y := by
    let S := closure D.inner ∩ (fun x => |detField D ha x|) ⁻¹' Ici (Real.exp (L-N))
    have hs : IsClosed S := hc.abs.preimage_isClosed_of_isClosed isClosed_closure isClosed_Ici
    refine ⟨Sᶜ,hs.isOpen_compl,?_,?_⟩
    · intro y hy hm
      have he : detField D ha y = 0 := hy.2
      have h₀ : Real.exp (L-N) ≤ |detField D ha y| := hm.2
      rw [he,abs_zero] at h₀
      exact not_le.mpr (Real.exp_pos _) h₀
    · intro y hy hw
      have he : |detField D ha y| ≤ Real.exp (L-N) :=
        (lt_of_not_ge (fun h => hy ⟨subset_closure hw,h⟩)).le
      rw [detField,closed_inner D ha hw] at he
      have hi' := Real.log_le_log (abs_pos.mpr (det_nonzero (hi.1 y hw))) he
      rw [Real.log_abs,Real.log_exp] at hi'
      unfold H logDet
      linarith
  have hm := blowup_null ha hh hp hz he
  filter_upwards [D.ae_mem_boundary,show ∀ᵐ y ∂D.surfaceMeasure, y ∉ Z by
    rw [ae_iff];simpa using hm] with y hy hn
  exact fun h => hn ⟨wall_closure D hy,h⟩

end KS
end Szego.Geometry
