import SzegoDomain.CentralExponential

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

variable {ha : a ∈ D.inner} {p : Space (n+1)}

lemma extend_column (hn : 1 < n) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hp : p ∈ D.inner) {u : W → Cl n} {q : Cl n} (hq : q ≠ 0)
    (hu : AnalyticOnNhd ℝ u D.inner)
    (hb : ∃ C : ℝ, ∀ y ∈ D.inner, ‖u y‖ ≤ C)
    (he : ∀ᶠ y in 𝓝 p, kernel D ha y * u y = q)
    (hh : ∀ᶠ y in 𝓝 p, lap (axes (n+1)) u y = 0) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hk : AnalyticOnNhd ℝ (fun y => kernel D ha y * u y) D.inner :=
    fun y hy => (((decode n).analyticAt _).comp (szego_analytic D ha y hy)).fun_mul (hu y hy)
  have hl : AnalyticOnNhd ℝ (lap (axes (n+1)) u) D.inner := by
    intro y hy
    exact Finset.analyticAt_fun_sum _ fun i _ =>
      analytic_pd (analytic_pd (hu y hy) (axis i)) (axis i)
  have h₁ : EqOn (fun y => kernel D ha y * u y) (fun _ => q) D.inner :=
    hk.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hp he
  have h₂ : EqOn (lap (axes (n+1)) u) (fun _ => 0) D.inner :=
    hl.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hp hh
  have hnq : encode n q ≠ 0 := by
    intro h
    exact hq (represent_injective _ (h.trans (map_zero (represent n)).symm))
  obtain ⟨C,hC⟩ := hb
  have hg : GrowthNear D u 0 := by
    refine ⟨1,|C|+1,one_pos,by positivity,fun y _ hy _ => ?_⟩
    rw [pow_zero,one_mul]
    exact (hC _ hy.1).trans ((le_abs_self _).trans (lt_add_one _).le)
  have hs (y) (hy : y ∈ D.inner) : solvesLaplace (encode n ∘ u) y :=
    solves_map _ ⟨(hu y hy).contDiffAt,h₂ hy⟩
  refine polynomial_column_ball D (by omega) ha hnq (fun _ hy => (hs _ hy).1)
    (fun _ hy => (hs _ hy).2) ?_ (hg.linear (encode n))
  intro y hy
  rw [← encode_kernel D ha hy,Function.comp_apply,← encode_mul]
  exact congrArg (encode n) (h₁ hy)

lemma LocalPair.restrict (h : LocalPair U F G) {S : Set W} (ho : IsOpen S) (hs : S ⊆ U) :
    LocalPair S F G :=
  ⟨ho,fun _ hx => h.reg _ (hs hx),fun _ hx => h.inv _ (hs hx),fun _ hx => h.fg _ (hs hx),
    fun _ hx => h.gf _ (hs hx),fun _ hx => h.left _ (hs hx),fun _ hx => h.right _ (hs hx)⟩

lemma LocalPair.null_column (h : LocalPair U (kernel D ha) G) (hn : n ≤ 3) (hd : 1 < n)
    (hc : IsPreconnected D.inner) (hs : U ⊆ D.inner) (ht : IsPreconnected U)
    (hp : p ∈ U) {z : Cl n} (hz : z ≠ 0)
    (he : ∀ y ∈ U, vertical (kernel D ha) G y * vertical (kernel D ha) G y * z = 0) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let F := kernel D ha
  let c := -(2:ℝ) • s (rows F G p) 0
  let u := partialColumn F c z p
  let q := normField F p*z
  have heq (y) (hy : y ∈ U) : F y * u y = q := h.exponential hn ht he hp y hy
  have h0 : q ≠ 0 := by
    intro hq
    have hh : (barMap n (G p) * G p) * (F p * barMap n (F p)) = 1 := by
      have hi : G p * F p = 1 := h.gf p hp
      rw [mul_assoc,← mul_assoc (G p),hi,one_mul,← bar_mul,show F p * G p = 1 from h.fg p hp]
      rw [barMap_eq];apply represent_injective n;rw [represent_conjugate,map_one,transpose_one]
    change F p * barMap n (F p) * z = 0 at hq
    have hv := congrArg ((barMap n (G p) * G p) * ·) hq
    rw [← mul_assoc,hh,one_mul,mul_zero] at hv
    exact hz hv
  have hu : AnalyticOnNhd ℝ u D.inner := by
    intro y hy
    have hv : AnalyticAt ℝ F y := ((decode n).analyticAt _).comp (szego_analytic D ha y hy)
    exact ((barMap n).analyticAt _).comp hv |>.fun_mul
      ((evolve_analytic c p y).fun_mul analyticAt_const)
  have hb : ∃ C : ℝ, ∀ y ∈ D.inner, ‖u y‖ ≤ C := by
    have hev : Continuous (evolve c p) :=
      continuous_iff_continuousAt.mpr fun y => (evolve_analytic c p y).continuousAt
    have hu' : ContinuousOn (partialColumn (closed D ha) c z p) (closure D.inner) :=
      ((barMap n).continuous.comp_continuousOn (closed_cont D (by omega) ha)).mul
        (hev.continuousOn.mul continuousOn_const)
    obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hu'
    refine ⟨C,fun y hy => ?_⟩
    have he' := hC y (subset_closure hy)
    rw [partialColumn,closed_eq D ha hy] at he'
    exact he'
  refine extend_column hd hc ha (hs hp) h0 hu hb (eventually_of_mem (h.op.mem_nhds hp) heq) ?_
  filter_upwards [h.op.mem_nhds hp] with y hy
  let L := (ContinuousLinearMap.mul ℝ (Cl n)).flip q
  have hh : u =ᶠ[𝓝 y] L ∘ G := by
    filter_upwards [h.op.mem_nhds hy] with x hx
    change u x = G x * q
    rw [← heq x hx,← mul_assoc,show G x * F x = 1 from h.gf x hx,one_mul]
  rw [lap_congr hh,lap_map _ (h.inv y hy).1,(h.inv y hy).2,map_zero]

end RightLow
end Para
end Szego.Geometry
