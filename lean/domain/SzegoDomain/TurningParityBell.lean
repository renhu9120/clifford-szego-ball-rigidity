import SzegoDomain.BellFamilyPole
import SzegoDomain.TurningParity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

variable {c : ℂ}

theorem parity (h : Orbit Ω γ) (ht : 0 < T) (hp : Function.Periodic γ T)
    (hc : (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = 2*Real.pi ∨
      (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = -(2*Real.pi))
    (hu : ‖c‖ = 1) {G : E → ℂ} (hg : ContinuousOn G (range γ))
    (he : ∀ x ∈ range γ, point.symm (Ω.normal x) * (G x)^2 = -c*(‖G x‖:ℂ)^2) :
    ∃ x ∈ range γ, G x = 0 := by
  by_contra! hn
  obtain ⟨r,hr,hflip,hroot⟩ := tangent_root h ht hp hc
  let F := G ∘ γ
  have hF : Continuous F := continuous_iff_continuousAt.mpr fun s =>
    (hg _ (mem_range_self s)).tendsto.comp (tendsto_nhdsWithin_iff.mpr
      ⟨h.continuous.continuousAt.tendsto,Eventually.of_forall fun t => mem_range_self t⟩)
  have hz (s) : (‖F s‖:ℂ) ≠ 0 := Complex.ofReal_ne_zero.mpr
    (norm_ne_zero_iff.mpr (hn _ (mem_range_self s)))
  let H (s : ℝ) := r s * F s / (‖F s‖:ℂ)
  have hh : ContinuousOn H (Icc 0 T) :=
    (hr.mul hF.continuousOn).div
      (Complex.continuous_ofReal.comp hF.norm).continuousOn (fun s _ => hz s)
  have hs (s) (hs : s ∈ Icc 0 T) : H s ^ 2 = Complex.I * -c := by
    have he' : point.symm (Ω.normal (γ s)) * (F s)^2 = -c*(‖F s‖:ℂ)^2 :=
      he _ (mem_range_self s)
    unfold H
    rw [div_pow,mul_pow,hroot s hs,mul_assoc,he',← mul_assoc,
      mul_div_cancel_right₀ _ (pow_ne_zero _ (hz s))]
  have h₀ := hs 0 ⟨le_rfl,ht.le⟩
  have hne : H 0 ≠ 0 := by
    intro hz'
    rw [hz',zero_pow (by decide : 2 ≠ 0)] at h₀
    exact mul_ne_zero Complex.I_ne_zero
      (neg_ne_zero.mpr (norm_ne_zero_iff.mp (hu.trans_ne one_ne_zero))) h₀.symm
  apply square_no_flip ht H hh hne (fun s hs' => (hs _ hs').trans h₀.symm)
  have hFT : F T = F 0 := congrArg G (by simpa using hp 0)
  unfold H
  rw [hflip,hFT,neg_mul,neg_div]

lemma bell_continuous (hp : p ∈ Ω.inner) (c : ℂ) :
    ContinuousOn (bellValue hp c) Ω.boundary :=
  numberL.continuous.comp_continuousOn
    (((closed_cont Ω (by decide) hp).mono (wall_closure Ω)).sub
      (continuousOn_const.mul (wallL_cont hp)))

theorem bell_zero (h : Orbit Ω γ) (ht : 0 < T) (hp : Function.Periodic γ T)
    (hc : (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = 2*Real.pi ∨
      (∫ s in (0:ℝ)..T, curvature Ω (γ s)) = -(2*Real.pi))
    (ha : p ∈ Ω.inner) (hu : ‖c‖ = 1) :
    ∃ x ∈ range γ, bellValue ha c x = 0 ∧ poleBell ha c x = 0 := by
  have hw : range γ ⊆ Ω.boundary := range_subset_iff.mpr h.wall
  obtain ⟨x,hx,he⟩ := parity h ht hp hc hu ((bell_continuous ha c).mono hw)
    (fun _ hy => bell_boundary_sq ha hu (hw hy))
  exact ⟨x,hx,he,by rw [poleBell_eq ha c (not_pole ha (hw hx)),he,mul_zero]⟩


end Szego.Geometry.Para.Plane.Turning
