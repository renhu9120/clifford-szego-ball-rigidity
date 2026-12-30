import SzegoDomain.TurningLog

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

lemma secant_cont (hg : ContDiff ℝ ∞ g) :
    Continuous (fun p : ℝ × ℝ => dslope g p.1 p.2) := by
  rw [continuous_iff_continuousAt]
  rintro ⟨s,t⟩
  by_cases h : t = s
  · subst t
    have hd := hg.contDiffAt.hasStrictDerivAt
      ((hg.differentiable (by simp)) s).hasDerivAt (by simp)
    rw [ContinuousAt]
    apply Metric.tendsto_nhds.mpr
    intro ε hε
    let c : NNReal := ⟨ε/2,by positivity⟩
    obtain ⟨S,hS,ha⟩ := hd.hasStrictFDerivAt.approximates_deriv_on_nhds
      (c := c) (Or.inr (show 0 < ε/2 by positivity))
    have hh := ((hg.continuous_deriv (by simp)).tendsto s).eventually (ball_mem_nhds _ hε)
    filter_upwards [continuousAt_fst.preimage_mem_nhds hS,continuousAt_snd.preimage_mem_nhds hS,
      continuousAt_fst.preimage_mem_nhds hh] with p hp hq hu
    rw [dslope_same]
    by_cases he : p.2 = p.1
    · rw [he,dslope_same];exact hu
    have hn := sub_ne_zero.mpr he
    have hb := ha p.2 hq p.1 hp
    rw [ContinuousLinearMap.toSpanSingleton_apply] at hb
    rw [dist_eq_norm,dslope_of_ne _ he,slope_def_module,
      ← inv_smul_smul₀ hn (deriv g s),← smul_sub,norm_smul,norm_inv,
      inv_mul_lt_iff₀ (norm_pos_iff.mpr hn)]
    exact hb.trans_lt (by
      change ε/2*‖p.2-p.1‖ < _
      rw [mul_comm]
      exact mul_lt_mul_of_pos_left (half_lt_self hε) (norm_pos_iff.mpr hn))
  · have ha : ContinuousAt (fun p : ℝ × ℝ => (p.2-p.1)⁻¹ • (g p.2-g p.1)) (s,t) :=
      ((continuousAt_snd.sub continuousAt_fst).inv₀ (sub_ne_zero.mpr h)).smul
        ((hg.continuous.continuousAt.comp continuousAt_snd).sub
          (hg.continuous.continuousAt.comp continuousAt_fst))
    refine ha.congr ?_
    filter_upwards [(isOpen_ne_fun continuous_snd continuous_fst).mem_nhds h] with p hp
    exact ((dslope_of_ne g hp).trans (slope_def_module _ _ _)).symm

def chord (T : ℝ) (g : ℝ → ℂ) (p : ℝ × ℝ) :=
  if p.2-p.1 = T then -(p.2-p.1)⁻¹ • dslope g p.1 (p.2-T)
  else (T-(p.2-p.1))⁻¹ • dslope g p.1 p.2

lemma chord_left {p : ℝ × ℝ} (hp : p.2-p.1 ≠ T) :
    chord T g p = (T-(p.2-p.1))⁻¹ • dslope g p.1 p.2 := by
  simp [chord,hp]

lemma chord_right (h : Function.Periodic g T) {p : ℝ × ℝ} (hp : p.2 ≠ p.1) :
    chord T g p = -(p.2-p.1)⁻¹ • dslope g p.1 (p.2-T) := by
  by_cases he : p.2-p.1 = T
  · simp [chord,he]
  rw [chord_left he,dslope_of_ne g hp,dslope_of_ne g (show p.2-T ≠ p.1 by
    intro he';apply he; linarith),slope_def_module,slope_def_module,h.sub_eq,
    smul_smul,smul_smul,show p.2-T-p.1 = -(T-(p.2-p.1)) by ring,inv_neg,neg_mul_neg,
    mul_comm (p.2-p.1)⁻¹]

lemma chord_cont (hg : ContDiff ℝ ∞ g) (ht : 0 < T) (h : Function.Periodic g T) :
    Continuous (chord T g) := by
  rw [continuous_iff_continuousAt]
  intro p
  have hu : Continuous (fun p : ℝ × ℝ => p.2 - p.1) := continuous_snd.sub continuous_fst
  by_cases he : p.2-p.1 = T
  · have hn : p.2 ≠ p.1 := sub_ne_zero.mp (he.symm ▸ ht.ne')
    have hs : Continuous (fun q : ℝ × ℝ => (q.1,q.2-T)) := by fun_prop
    have hw := ((secant_cont hg).comp hs).continuousAt (x := p)
    have hc : ContinuousAt (fun p : ℝ × ℝ => -(p.2-p.1)⁻¹ • dslope g p.1 (p.2-T)) p :=
      (hu.continuousAt.inv₀ (sub_ne_zero.mpr hn)).neg.smul hw
    have hq : ∀ᶠ q in 𝓝 p, q.2 ≠ q.1 := (isOpen_ne_fun continuous_snd continuous_fst).mem_nhds hn
    exact hc.congr (hq.mono fun _ hi => (chord_right h hi).symm)
  · have hc : ContinuousAt (fun p : ℝ × ℝ => (T-(p.2-p.1))⁻¹ • dslope g p.1 p.2) p :=
      ((continuousAt_const.sub hu.continuousAt).inv₀ (sub_ne_zero.mpr (Ne.symm he))).smul
        (secant_cont hg).continuousAt
    have hq : ∀ᶠ q in 𝓝 p, q.2-q.1 ≠ T := (isOpen_ne_fun hu continuous_const).mem_nhds he
    exact hc.congr (hq.mono fun _ hi => (chord_left hi).symm)


end Szego.Geometry.Para.Plane.Turning
