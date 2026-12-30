import SzegoDomain.CollarEstimate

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

lemma normal_approximation (s : Collar D) (hf : SmoothTest D F) (hz : ∀ y ∈ D.boundary, F y = 0)
    (m : ℕ) :
    ∃ B : V → Ops d, SmoothTest D B ∧ ∃ A : ℝ, 0 ≤ A ∧
      ∀ y ∈ D.inner, |D.ρ y| ≤ s.radius → ‖remainderWeight D F B y‖ ≤ A*|D.ρ y|^(m+1) := by
  obtain ⟨B,R,hb,hr,he⟩ := normal_cancellation s hf m
  obtain ⟨A,ha⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn (ContDiffOn.continuousOn hr)
  refine ⟨B,hb,|A|+1,by positivity,fun y hy hh => collar_bound s (hf.remainder hb)
    ?_ (abs_nonneg _) ?_ hy hh⟩
  · intro z h
    rw [remainderWeight,hz z h,show D.ρ z = 0 from h,zero_smul,sub_zero]
  · intro z h hc
    rw [he _ h hc,norm_smul,Real.norm_eq_abs,abs_pow]
    exact mul_le_mul_of_nonneg_left ((ha _ (subset_closure h)).trans (le_abs_self A)) (by positivity)

lemma flux_error_bound (s : Collar D) (hf : SmoothTest D F) (hz : ∀ y ∈ D.boundary, F y = 0)
    (hg : RightTest D g) (hp : PolyBound D g m) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ ⦃P : SmoothDomain d⦄ ⦃t : ℝ⦄, Level D P t → t ≤ s.radius →
      ‖fluxPair P g F‖ ≤ C*t*(P.surfaceMeasure.real univ+1) := by
  obtain ⟨B,hb,A,hA,ha⟩ := normal_approximation s hf hz m
  obtain ⟨C,hC,hc⟩ := uniform_flux hg hp hb
  obtain ⟨L,hL,hl⟩ := hp
  let K := L*‖coords d‖*A
  have hK : 0 ≤ K := by unfold K;positivity
  refine ⟨K+C,by positivity,?_⟩
  intro P t l ht
  have ht' := l.pos
  have hn (y) (hy : y ∈ P.boundary) : |D.ρ y| = t := by
    rw [l.wall hy,abs_neg,abs_of_pos ht']
  have he : fluxPair P g F - (-t) • fluxPair P g B =
      fluxPair P g (remainderWeight D F B) := by
    unfold fluxPair
    have hi : Integrable (fun y => (-t) • (g y * (normalMatrix P y * B y))) P.surfaceMeasure :=
      (flux_integrable l hg hb).smul (-t)
    rw [← integral_smul,← integral_sub (flux_integrable l hg hf) hi]
    apply integral_congr_ae
    filter_upwards [P.ae_mem_boundary] with y hy
    rw [remainderWeight,l.wall hy,mul_sub,mul_sub,mul_smul_comm,mul_smul_comm]
  have h1 : ‖fluxPair P g (remainderWeight D F B)‖ ≤ K*t*P.surfaceMeasure.real univ := by
    apply norm_integral_le_of_norm_le_const
    filter_upwards [P.ae_mem_boundary] with y hy
    have hi := l.inside (wall_closure P hy)
    have h2 := ha y hi ((hn y hy).trans_le ht)
    have h3 := hl y hi
    rw [hn y hy] at h2 h3
    have h4 : ‖normalMatrix P y‖ ≤ ‖coords d‖ := by
      have h := (coords d).le_opNorm (P.normal y)
      rwa [P.norm_normal_of_mem_boundary hy,mul_one] at h
    refine (norm_mul_le _ _).trans ((mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul h4 h2 (norm_nonneg _) (norm_nonneg (coords d)))) (norm_nonneg _)).trans ?_)
    rw [pow_succ]
    unfold K
    convert mul_le_mul_of_nonneg_right h3 (by positivity : 0 ≤ ‖coords d‖*A*t) using 1 <;> ring
  have h2 : ‖(-t) • fluxPair P g B‖ ≤ t*C := by
    rw [norm_smul,Real.norm_eq_abs,abs_neg,abs_of_pos ht']
    exact mul_le_mul_of_nonneg_left (hc l) ht'.le
  rw [← he] at h1
  have he' := norm_sub_le_norm_sub_add_norm_sub (fluxPair P g F) ((-t) • fluxPair P g B) 0
  simp only [sub_zero] at he'
  nlinarith [show 0 ≤ C*t*P.surfaceMeasure.real univ from
    mul_nonneg (by positivity) measureReal_nonneg, mul_nonneg hK ht'.le]

theorem flux_vanish (hf : SmoothTest D F) (hz : ∀ y ∈ D.boundary, F y = 0)
    (hg : RightTest D g) (hp : PolyBound D g m) {Q : ℕ → SmoothDomain d} {a : V}
    (hq : Exhaustion D a Q) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ i, Level D (Q i) (τ i)) :
    Tendsto (fun i => fluxPair (Q i) g F) atTop (𝓝 0) := by
  obtain ⟨s⟩ := has_collar D
  obtain ⟨C,hC,h⟩ := flux_error_bound s hf hz hg hp
  have hb := (ht.const_mul C).mul (hq.area.add_const 1)
  rw [mul_zero,zero_mul] at hb
  apply tendsto_zero_iff_norm_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hb
  filter_upwards [ht.eventually (gt_mem_nhds s.pos)] with i hi
  exact h (hl i) (le_of_lt hi)

end KS
end Szego.Geometry
