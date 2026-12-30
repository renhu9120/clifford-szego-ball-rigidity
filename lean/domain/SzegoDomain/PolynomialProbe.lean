import SzegoDomain.ColumnGrowth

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
variable {a : Space d} {Q : ℕ → SmoothDomain d}

lemma probe_growth (hd : 0 < d) {u : V → ℝ} (hu : GrowthNear D u m)
    (hh : ∀ y ∈ D.inner, solvesLaplace u y) (a : V) :
    GrowthNear D (probe (axes d) (coords d) a u) (m+1) := by
  obtain ⟨r,C,hr,hC,h⟩ := gradient_growth hd hu hh
  obtain ⟨A,hA⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (show ContinuousOn (fun x => coords d (x-a)) (closure D.inner) from
      ((coords d).continuous.comp (continuous_id.sub continuous_const)).continuousOn)
  let M := ‖(d:ℝ)-2‖ * ‖(1:Ops d)‖ * C + d * (C*(|A| * ‖coords d‖))
  have hM : 0 ≤ M := by unfold M;positivity
  refine ⟨r,M+1,hr,by positivity,?_⟩
  intro y p hy ht
  obtain ⟨hv,hp⟩ := h y p hy ht
  let δ := ‖y-p‖^(m+1)
  have hδ : 0 ≤ δ := by unfold δ;positivity
  have h0 : δ * ‖((d:ℝ)-2) • (u y • (1 : Ops d))‖ ≤ ‖(d:ℝ)-2‖ * ‖(1:Ops d)‖ * C := by
    rw [norm_smul,norm_smul,Real.norm_eq_abs (u y)]
    refine le_trans (le_of_eq ?_) (mul_le_mul_of_nonneg_left hv
      (by positivity : 0 ≤ ‖(d:ℝ)-2‖ * ‖(1:Ops d)‖))
    unfold δ
    ring
  have h1 (j : Fin d) : δ * ‖pd (axes d j) u y •
      (coords d (y-a) * coords d (axes d j))‖ ≤ C*(|A| * ‖coords d‖) := by
    have he := (axes d).orthonormal.1 j
    have hb := (coords d).le_opNorm (axes d j)
    rw [he,mul_one] at hb
    have hv' := (norm_mul_le _ _).trans (mul_le_mul
      ((hA y (subset_closure hy.1)).trans (le_abs_self A)) hb (norm_nonneg _) (abs_nonneg _))
    rw [norm_smul,Real.norm_eq_abs,← mul_assoc]
    exact mul_le_mul (hp _ he) hv' (norm_nonneg _) hC.le
  refine le_trans ?_ (lt_add_one M).le
  unfold probe M
  refine (mul_le_mul_of_nonneg_left (norm_add_le _ _) hδ).trans ?_
  rw [mul_add]
  apply add_le_add h0
  refine (mul_le_mul_of_nonneg_left (norm_sum_le _ _) hδ).trans ?_
  rw [Finset.mul_sum]
  simpa only [Finset.sum_const,Finset.card_univ,Fintype.card_fin,nsmul_eq_mul] using
    (Finset.sum_le_sum (s := Finset.univ) fun j _ => h1 j)

theorem probe_limit (hd : 2 ≤ d) (hq : Exhaustion D a Q) (ha : a ∈ D.inner)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hl : ∀ i, Level D (Q i) (τ i))
    {u : V → ℝ} (hu : GrowthNear D u m) (hh : ∀ y ∈ D.inner, solvesLaplace u y) :
    let g := probe (axes d) (coords d) a u
    (∀ i, Integrable (fun y => g y * szegoKernel D ha y) (Q i).surfaceMeasure) ∧
    Tendsto (fun i => ∫ y, g y * szegoKernel D ha y ∂(Q i).surfaceMeasure) atTop (𝓝 (g a)) := by
  intro g
  have hg : RightTest D g := fun x hx => ⟨probeDiff (hh x hx).1 a (axes d) (coords d),
    probe_monogenic (axes_frame d) (hh x hx).1 (hh x hx).2 a⟩
  have hp : 0 < d := by omega
  exact singular_reproduction hd hq ha ht hl hg ((probe_growth hp hu hh a).to_poly hp
    fun y hy => (hg y hy).1.continuousAt.continuousWithinAt)

end KS
end Szego.Geometry
