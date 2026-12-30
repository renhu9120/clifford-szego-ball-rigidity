import SzegoDomain.WeightedStokes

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
variable {F g B : Space d → Ops d} {m : ℕ}

def UniformPair (D : SmoothDomain d) (g B : V → Ops d) (k : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃P : SmoothDomain d⦄ ⦃t : ℝ⦄, Level D P t → ‖volumePair P g B k‖ ≤ C

lemma uniform_of_bound {C : ℝ} {k : ℕ} (hc : 0 ≤ C)
    (he : ∀ y ∈ D.inner, |D.ρ y| ^ k * ‖g y * B y‖ ≤ C) :
    UniformPair D g B k := by
  have hi : volume (closure D.inner) < ⊤ := D.isCompact_closure_inner.measure_lt_top
  refine ⟨C*volume.real (closure D.inner),mul_nonneg hc measureReal_nonneg,?_⟩
  intro P t l
  have hs : P.inner ⊆ closure D.inner :=
    (subset_closure.trans l.inside).trans subset_closure
  refine (norm_setIntegral_le_of_norm_le_const (C := C) ((measure_mono hs).trans_lt hi) ?_).trans
    (mul_le_mul_of_nonneg_left (measureReal_mono hs hi.ne) hc)
  intro y hy
  simp only [norm_smul,Real.norm_eq_abs,abs_pow]
  exact (mul_le_mul_of_nonneg_right (pow_le_pow_left₀ (abs_nonneg _) (l.weight hy) k)
    (norm_nonneg _)).trans (he _ (l.inside (subset_closure hy)))

lemma PolyBound.mul_bound (h : PolyBound D g m) (hb : SmoothTest D B) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ y ∈ D.inner, |D.ρ y|^m * ‖g y * B y‖ ≤ C := by
  obtain ⟨L,hL,hl⟩ := h
  obtain ⟨A,ha⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (ContDiffOn.continuousOn hb)
  refine ⟨L*|A|,by positivity,fun y hy => ?_⟩
  refine (mul_le_mul_of_nonneg_left (norm_mul_le _ _) (by positivity)).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul (hl y hy) ((ha y (subset_closure hy)).trans (le_abs_self A))
    (norm_nonneg _) hL

lemma uniform_away (h : PolyBound D g m) (hb : SmoothTest D B)
    {r : ℝ} (hr : 0 < r) (hz : ∀ y, |D.ρ y| ≤ r → B y = 0)
    {k : ℕ} (hk : k ≤ m) : UniformPair D g B k := by
  obtain ⟨A,hA,ha⟩ := h.mul_bound hb
  refine uniform_of_bound (C := A/r^(m-k)) (by positivity) (fun y hy => ?_)
  by_cases he : |D.ρ y| ≤ r
  · rw [hz y he,mul_zero,norm_zero,mul_zero]; positivity
  rw [le_div_iff₀ (by positivity),mul_right_comm]
  refine (mul_le_mul_of_nonneg_right (mul_le_mul_of_nonneg_left
    (pow_le_pow_left₀ hr.le (le_of_not_ge he) (m-k)) (by positivity)) (norm_nonneg _)).trans ?_
  rw [← pow_add,Nat.add_sub_of_le hk]
  exact ha y hy

lemma uniform_sum (hg : RightTest D g) (hb : SmoothTest D B) (hf : SmoothTest D F)
    {k : ℕ} (h : UniformPair D g B k) (h' : UniformPair D g F k) :
    UniformPair D g (fun y => B y + F y) k := by
  obtain ⟨C,hC,hc⟩ := h
  obtain ⟨A,hA,ha⟩ := h'
  refine ⟨C+A,by positivity,?_⟩
  intro P t l
  have he : volumePair P g (fun y => B y + F y) k = volumePair P g B k + volumePair P g F k := by
    unfold volumePair
    simp only [mul_add,smul_add]
    exact integral_add (volume_integrable l hg hb k) (volume_integrable l hg hf k)
  rw [he]
  exact (norm_add_le _ _).trans (add_le_add (hc l) (ha l))

lemma uniform_step (hg : RightTest D g) (hf : SmoothTest D F) {k : ℕ}
    (h : UniformPair D g (wallDirac D F) (k+1)) :
    UniformPair D g (gradAction D F) k := by
  obtain ⟨C,hC,hc⟩ := h
  refine ⟨C,hC,?_⟩
  intro P t l
  have he := congrArg norm (weighted_stokes l hg hf k)
  rw [norm_smul,Real.norm_of_nonneg (by positivity),norm_neg] at he
  exact (le_mul_of_one_le_left (norm_nonneg _) (by simp : (1:ℝ) ≤ k+1)).trans (he.trans_le (hc l))

theorem uniform_volume (hg : RightTest D g) (h : PolyBound D g m)
    (hb : SmoothTest D B) {k : ℕ} (hk : k ≤ m) : UniformPair D g B k := by
  obtain ⟨s⟩ := has_collar D
  induction hk using Nat.decreasingInduction generalizing B with
  | self =>
    obtain ⟨C,hC,hc⟩ := h.mul_bound hb
    exact uniform_of_bound hC hc
  | of_succ k hk ih =>
    let F := fun y => s.symbol y * B y
    have hf : SmoothTest D F := s.symbol_reg.contDiffOn.mul hb
    let H := gradAction D F
    have hh : SmoothTest D H := hf.gradAction
    have he : UniformPair D g H k := uniform_step hg hf (ih hf.dirac)
    let R := fun y => B y - H y
    have hr : SmoothTest D R := ContDiffOn.sub hb hh
    have hz (y) (hy : |D.ρ y| ≤ s.radius) : R y = 0 := by
      unfold R H gradAction F
      rw [← mul_assoc,s.symbol_one hy,one_mul,sub_self]
    have hi := uniform_sum hg hr hh (uniform_away h hr s.pos hz hk.le) he
    simpa only [R,sub_add_cancel] using hi

theorem uniform_flux (hg : RightTest D g) (h : PolyBound D g m) (hf : SmoothTest D F) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃P : SmoothDomain d⦄ ⦃t : ℝ⦄, Level D P t → ‖fluxPair P g F‖ ≤ C := by
  obtain ⟨C,hC,hc⟩ := uniform_volume hg h hf.dirac (Nat.zero_le m)
  exact ⟨C,hC,fun _ _ l => by rw [flux_volume l hg hf];exact hc l⟩

end KS
end Szego.Geometry
