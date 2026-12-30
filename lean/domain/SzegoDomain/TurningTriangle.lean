import SzegoDomain.TurningSlope

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Turning
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

open Flow
variable {g : ℝ → ℂ} {T : ℝ}

def triangle (T : ℝ) : Set (ℝ × ℝ) :=
  (Icc 0 T ×ˢ Icc 0 T) ∩ {p | p.1 ≤ p.2}

lemma triangle_compact (T : ℝ) : IsCompact (triangle T) :=
  (isCompact_Icc.prod isCompact_Icc).inter_right (isClosed_le continuous_fst continuous_snd)

lemma triangle_star (T : ℝ) : StarConvex ℝ 0 (triangle T) := by
  intro p hp a b ha hb he
  rw [smul_zero,zero_add]
  have hh : b ≤ 1 := by linarith
  obtain ⟨⟨⟨h1,h2⟩,⟨h3,h4⟩⟩,h5⟩ := hp
  exact ⟨⟨⟨mul_nonneg hb h1,(mul_le_of_le_one_left h1 hh).trans h2⟩,
    ⟨mul_nonneg hb h3,(mul_le_of_le_one_left h3 hh).trans h4⟩⟩,mul_le_mul_of_nonneg_left h5 hb⟩

lemma chord_diag (ht : 0 < T) (g : ℝ → ℂ) (s : ℝ) :
    chord T g (s,s) = T⁻¹ • deriv g s := by
  rw [chord_left (by simp [ht.ne] : (s,s).2-(s,s).1 ≠ T)]
  simp [dslope_same]

lemma chord_edge (_ht : 0 < T) (h : Function.Periodic g T) (hs : t ∈ Ioo 0 T) :
    chord T g (0,t) = ((T-t)⁻¹*t⁻¹) • (g t-g 0) ∧
    chord T g (t,T) = -((T-t)⁻¹*t⁻¹) • (g t-g 0) := by
  have he : g T = g 0 := by simpa using h 0
  obtain ⟨h1,h2⟩ := hs
  rw [chord_left (by dsimp only;linarith : (0,t).2-(0,t).1 ≠ T),
    chord_left (by dsimp only;linarith : (t,T).2-(t,T).1 ≠ T)]
  simp only [sub_zero,sub_sub_cancel,dslope_of_ne g h1.ne',dslope_of_ne g h2.ne',
    slope_def_module,smul_smul,he,mul_comm t⁻¹,← neg_sub (g t) (g 0),smul_neg,neg_smul]
  simp

lemma chord_ne (ht : 0 < T) (h : Function.Periodic g T) (hi : InjOn g (Ico 0 T))
    (hd : ∀ t, deriv g t ≠ 0) (p : ℝ × ℝ) (hp : p ∈ triangle T) :
    chord T g p ≠ 0 := by
  rcases p with ⟨s,t⟩
  obtain ⟨⟨⟨hs,hs'⟩,⟨hu,hu'⟩⟩,hst⟩ := hp
  change s ≤ t at hst
  change 0 ≤ s at hs
  change t ≤ T at hu'
  rcases hst.eq_or_lt with he|hlt
  · subst t
    rw [chord_diag ht]
    exact smul_ne_zero (inv_ne_zero ht.ne') (hd _)
  by_cases hT : t-s = T
  · have he : s = 0 := by linarith
    have he' : t = T := by linarith
    subst s t
    rw [chord_right h (show (0,T).2 ≠ (0,T).1 from ht.ne')]
    simp only [sub_zero,sub_self,dslope_same]
    exact smul_ne_zero (neg_ne_zero.mpr (inv_ne_zero ht.ne')) (hd 0)
  have he : g t ≠ g s := by
    rcases hu'.eq_or_lt with rfl|ht'
    · have ht0 : g t = g 0 := by simpa using h 0
      rw [ht0]; exact fun hh => hT (by rw [← hi ⟨le_rfl,ht⟩ ⟨hs,hlt⟩ hh,sub_zero])
    exact fun hh => hlt.ne' (hi ⟨hs.trans hlt.le,ht'⟩ ⟨hs,hlt.trans ht'⟩ hh)
  rw [chord_left (show (s,t).2-(s,t).1 ≠ T from hT)]
  dsimp only
  rw [dslope_of_ne g hlt.ne',slope_def_module]
  exact smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr (Ne.symm hT)))
    (smul_ne_zero (inv_ne_zero (sub_ne_zero.mpr hlt.ne')) (sub_ne_zero.mpr he))

theorem chord_log (hg : ContDiff ℝ ∞ g) (ht : 0 < T) (h : Function.Periodic g T)
    (hi : InjOn g (Ico 0 T)) (hd : ∀ t, deriv g t ≠ 0) :
    ∃ L : ℝ × ℝ → ℂ, ContinuousOn L (triangle T) ∧
      ∀ p ∈ triangle T, Complex.exp (L p) = chord T g p :=
  compact_log (triangle_compact T) ⟨⟨⟨le_rfl,ht.le⟩,⟨le_rfl,ht.le⟩⟩,(le_rfl : (0:ℝ) ≤ 0)⟩
    (triangle_star T) (chord_cont hg ht h).continuousOn (chord_ne ht h hi hd)


end Szego.Geometry.Para.Plane.Turning
