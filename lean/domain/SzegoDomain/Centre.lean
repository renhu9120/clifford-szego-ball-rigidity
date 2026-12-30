import SzegoDomain.AnalyticLayer

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

theorem projected_centre (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    KernelRepresentative D ha (fun _ => (R * (R^d)⁻¹ / sphereArea d) • (1 : Ops d)) := by
  let c := (R * (R^d)⁻¹ / sphereArea d) • (1 : Ops d)
  have s := smooth_surface D hd
  have ht : (datumLp D ha : V → Ops d) =ᶠ[ae D.surfaceMeasure] fun _ => c := by
    filter_upwards [(datum_l2 D ha).coeFn_toLp,s.support.1] with y hq hy
    have hy' := hy
    rw [he,frontier_ball a hr.ne',mem_sphere,dist_eq_norm] at hy'
    have hm (z) (hz : z ∈ closure D.inner) : ‖z-a‖ ≤ ‖y-a‖ := by
      rw [he,closure_ball a hr.ne',mem_closedBall,dist_eq_norm] at hz
      rwa [hy']
    have hn := far_normal s hy (hy'.symm ▸ hr) hm
    rw [hy'] at hn
    rw [show datumLp D ha y = cauchyDatum D a y from hq,cauchyDatum,normalWeight,cauchy,
      hy',hn,map_smul,smul_mul_assoc,mul_smul_comm,mul_smul_comm,cliff_sq (axes_frame d),
      s.normal y hy]
    simp only [one_pow,one_smul,smul_smul,c]
    congr 1
    rw [div_eq_mul_inv]
    ring
  have hreg : datumLp D ha ∈ regularTraces D (coords d) :=
    ⟨fun _ => c,fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd],ht⟩
  have hm : datumLp D ha ∈ traceSpace D (coords d) :=
    (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
      (Submodule.subset_span hreg)
  refine ⟨?_,fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd]⟩
  change (szegoProjection D (datumLp D ha) : V → Ops d) =ᶠ[ae D.surfaceMeasure] _
  rw [szego_fixed D hm]
  exact ht

lemma KernelRepresentative.analytic {D : SmoothDomain d} {a : V} {ha : a ∈ D.inner}
    {F : V → Ops d} (h : KernelRepresentative D ha F) (hd : 0 < d) :
    AnalyticOnNhd ℝ F D.inner := by
  intro x hx
  apply (szego_analytic D ha x hx).congr
  exact eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => h.interior hd hy

/-- A closed representative formulation. This statement does not assert
that such a representative exists on every domain. -/
theorem regular_inverse_iff (D : SmoothDomain d) (hd : 2 < d) (hc : IsPreconnected D.inner)
    {a : V} (ha : a ∈ D.inner) :
    (∃ F : V → Ops d, KernelRepresentative D ha F ∧
      (∀ x ∈ closure D.inner, IsUnit (F x)) ∧
      ∃ p ∈ D.inner, ∀ᶠ x in 𝓝 p, lap (axes d) (Ring.inverse ∘ F) x = 0) ↔
      ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hp : 0 < d := by omega
  have iffF (F) (h : KernelRepresentative D ha F) :=
    smooth_closed_iff D hd hc ha (axes_frame d) (axes_pairing d)
      (h.reproduces hp) h.smooth h.mono_closed (h.analytic hp)
  constructor
  · rintro ⟨F,h,inv⟩
    exact (iffF F h).mp inv
  · rintro ⟨R,hr,he⟩
    have h := projected_centre D hd.le ha hr he
    exact ⟨_,h,(iffF _ h).mpr ⟨R,hr,he⟩⟩

end Szego.Geometry
