import SzegoDomain.GreenBarrier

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

lemma barrier_bulk (D : SmoothDomain d) {C : ℝ}
    (hb : ∀ y ∈ D.boundary, ballDiv (concaveForm D C) y < 0)
    (hf : ∀ y ∈ D.inner, solvesLaplace f y) (hp : ∀ y ∈ D.inner, 0 ≤ f y) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ ⦃P : SmoothDomain d⦄ ⦃t⦄, Level D P t →
      (∫ y, f y * concaveForm D C y (P.normal y) ∂P.surfaceMeasure) ≤ M := by
  let H := ballDiv (concaveForm D C)
  have hh : Continuous H := continuous_iff_continuousAt.mpr fun _ =>
    continuous_div (concave_reg D C).contDiffAt
  let K := closure D.inner ∩ {y | 0 ≤ H y}
  have hk : IsCompact K := D.isCompact_closure_inner.inter_right
    (isClosed_le continuous_const hh)
  have hs : K ⊆ D.inner := by
    intro y hy
    by_contra he
    have hu : y ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq];exact ⟨hy.1,he⟩
    exact not_le.mpr (hb y hu) hy.2
  have hc : ContinuousOn (fun y => f y * H y) D.inner :=
    fun y hy => ((hf y hy).1.continuousAt.mul hh.continuousAt).continuousWithinAt
  obtain ⟨B,hB⟩ := hk.exists_bound_of_continuousOn (hc.mono hs)
  have hm : volume (closure D.inner) < ⊤ := D.isCompact_closure_inner.measure_lt_top
  refine ⟨|B| * volume.real (closure D.inner),mul_nonneg (abs_nonneg _) measureReal_nonneg,?_⟩
  intro P t l
  rw [← scalar_green l hf C]
  have sub := (subset_closure.trans l.inside).trans subset_closure
  have hi := inner_integrable_cont P (hc.mono l.inside)
  have he (x) (hx : x ∈ P.inner) : f x * H x ≤ |B| := by
    by_cases hz : 0 ≤ H x
    · have h := hB x ⟨sub hx,hz⟩
      rw [Real.norm_eq_abs] at h
      exact (le_abs_self _).trans (h.trans (le_abs_self _))
    exact (mul_nonpos_of_nonneg_of_nonpos (hp _ (l.inside (subset_closure hx)))
      (le_of_not_ge hz)).trans (abs_nonneg _)
  refine (setIntegral_mono_on hi (integrableOn_const (measure_mono sub |>.trans_lt hm).ne)
    P.isOpen_inner.measurableSet he).trans ?_
  rw [setIntegral_const,smul_eq_mul,mul_comm]
  exact mul_le_mul_of_nonneg_left (measureReal_mono sub hm.ne) (abs_nonneg _)

lemma slope_level (l : Level D P t) (hx : x ∈ P.boundary) {C : ℝ} (hc : 0 < C) :
    ‖gradient D.ρ x‖ ≤ concaveForm D C x (P.normal x) := by
  have hg := P.gradient_ne_zero _ hx
  rw [concaveForm,smul_apply,smul_eq_mul,← inner_gradient_left,← l.grad,
    SmoothDomain.normal,real_inner_smul_right,real_inner_self_eq_norm_sq,l.wall hx]
  have hp := norm_pos_iff.mpr hg
  rw [sq,inv_mul_cancel_left₀ hp.ne']
  exact le_mul_of_one_le_left hp.le (by nlinarith [l.pos])

theorem positive_mass (D : SmoothDomain d) (hf : ∀ y ∈ D.inner, solvesLaplace f y)
    (hp : ∀ y ∈ D.inner, 0 ≤ f y) :
    ∃ r M : ℝ, 0 < r ∧ 0 ≤ M ∧ ∀ ⦃P : SmoothDomain d⦄ ⦃t⦄, Level D P t → t ≤ r →
      (∫ y, f y ∂P.surfaceMeasure) ≤ M := by
  obtain ⟨r,hr,_,c,hc,hg⟩ := D.exists_collar
  obtain ⟨C,hC,hb⟩ := strict_barrier D
  obtain ⟨M,hM,hm⟩ := barrier_bulk D hb hf hp
  refine ⟨r,M/c,hr,by positivity,?_⟩
  intro P t l ht
  have h : ContinuousOn f P.boundary := fun y hy =>
    (hf _ (l.inside (wall_closure P hy))).1.continuousAt.continuousWithinAt
  have hh := (concave_reg D C).continuous.continuousOn.clm_apply
    (P.continuousOn_normal.mono fun x (hx : x ∈ P.boundary) => P.gradient_ne_zero x hx)
  rw [le_div_iff₀ hc,← integral_mul_const]
  refine (integral_mono_ae (P.integrable_of_continuousOn h |>.mul_const c)
    (P.integrable_of_continuousOn (h.mul hh)) ?_).trans (hm l)
  filter_upwards [P.ae_mem_boundary] with y hy
  have hρ := hg y (by rw [l.wall hy,abs_neg,abs_of_pos l.pos];exact ht)
  exact mul_le_mul_of_nonneg_left (hρ.trans (slope_level l hy hC))
    (hp _ (l.inside (wall_closure P hy)))

end KS
end Szego.Geometry
