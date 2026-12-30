import SzegoDomain.WallComparison

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def WallModulus (D : SmoothDomain d) (β : ℝ) (F : V → Ops d) :=
  ∃ r C : ℝ, 0 < r ∧ 0 ≤ C ∧ ∀ x ∈ closure D.inner, ∀ p ∈ D.boundary, ‖x-p‖ < r →
    ‖F x - F p‖ ≤ C*‖x-p‖^β

theorem continuous_of_modulus (D : SmoothDomain d) {β : ℝ} (hβ : 0 < β)
    {F : V → Ops d} (hc : ∀ x ∈ D.inner, ContinuousAt F x) (hm : WallModulus D β F) :
    ContinuousOn F (closure D.inner) := by
  obtain ⟨r,C,hr,_,h⟩ := hm
  intro p hp
  by_cases hi : p ∈ D.inner
  · exact (hc p hi).continuousWithinAt
  have hb : p ∈ D.boundary := by
    rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
    exact ⟨hp,hi⟩
  have ht : Continuous (fun x : V => C*‖x-p‖^β) :=
    continuous_const.mul ((Real.continuous_rpow_const hβ.le).comp (continuous_id.sub continuous_const).norm)
  have hlim : Tendsto (fun x : V => C*‖x-p‖^β) (𝓝[closure D.inner] p) (𝓝 0) := by
    simpa only [sub_self,norm_zero,Real.zero_rpow hβ.ne',mul_zero] using
      (ht.continuousWithinAt (s := closure D.inner) (x := p)).tendsto
  apply tendsto_iff_norm_sub_tendsto_zero.mpr
  refine squeeze_zero' (Eventually.of_forall (fun _ => norm_nonneg _)) ?_ hlim
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (ball_mem_nhds p hr)] with x hx hr'
  exact h x hx p hb (by rw [← dist_eq_norm];exact hr')

def closedKernel (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :=
  glued D (szegoTrace D ha) (continuousTrace D ha)

lemma closed_inner (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    EqOn (closedKernel D ha) (szegoKernel D ha) D.inner :=
  fun _ hx => ite_eq_left hx

lemma closed_wall (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    EqOn (closedKernel D ha) (continuousTrace D ha) D.boundary :=
  fun _ hx => glued_wall D _ _ hx

theorem closed_ae (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    closedKernel D ha =ᶠ[ae D.surfaceMeasure] (szegoTrace D ha).val :=
  EventuallyEq.trans (D.ae_mem_boundary.mono fun _ hx => closed_wall D ha hx)
    (trace_ae D hd ha)

theorem kernel_modulus (D : SmoothDomain d) (hd : 2 ≤ d)
    {a : V} (ha : a ∈ D.inner) {β : ℝ} (hβ : 0 < β) (hβ' : β < 1) :
    WallModulus D β (closedKernel D ha) := by
  obtain ⟨α,ha₁,ha₂⟩ := exists_between hβ'
  obtain ⟨r,C,hr,hC,h⟩ := wall_estimate D hd (h := szegoTrace D ha)
    (trace_ae D hd ha) (trace_continuous D hd ha) hβ ha₁ ha₂
    (trace_holder D hd (hβ.trans ha₁) ha₂ ha) (trace_holder D hd hβ hβ' ha)
  exact ⟨r,C,hr,hC,fun x hx p hp ht => by rw [closed_wall D ha hp];exact h x hx p hp ht⟩

theorem closed_continuous (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ContinuousOn (closedKernel D ha) (closure D.inner) := by
  refine continuous_of_modulus D (by norm_num : (0:ℝ) < 1/2) ?_
    (kernel_modulus D hd ha (by norm_num) (by norm_num))
  intro x hx
  exact (szego_interior D (by omega) ha hx).1.continuousAt.congr_of_eventuallyEq
    (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => closed_inner D ha hy)

theorem nontangential_trace (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∀ᵐ y ∂D.surfaceMeasure, angularLimit D (szegoKernel D ha) y ((szegoTrace D ha).val y) := by
  filter_upwards [D.ae_mem_boundary,closed_ae D hd ha] with y hy he
  intro r _
  rw [← he]
  have hl := ((closed_continuous D hd ha) y (wall_closure D hy)).tendsto.mono_left
    ((cone_inside D y r).trans (nhdsWithin_mono _ subset_closure))
  exact hl.congr' (eventually_of_mem ((cone_inside D y r) self_mem_nhdsWithin)
    (fun _ hx => closed_inner D ha hx))

end KS
end Szego.Geometry
