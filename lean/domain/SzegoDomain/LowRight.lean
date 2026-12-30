import SzegoDomain.ExceptionalColumn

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

variable {ha : a ∈ D.inner}

lemma square_commuting (hx : x ∈ D.inner)
    (h : ∀ i, Commute (kernel D ha x) (pd (axis i) (kernel D ha) x)) :
    ProductEquation D ha 1 x := by
  let F := kernel D ha
  have hf : DifferentiableAt ℝ F x :=
    ((decode n).differentiableAt.comp x (szego_analytic D ha _ hx).differentiableAt)
  have hv : (∑ i, gen n i * pd (axis i) F x) = 0 := kernel_monogenic ha hx
  have hh : equation .left (fun y => F y * F y) x := by
    change (∑ i, gen n i * pd (axis i) (fun y => F y * F y) x) = 0
    have hc (i) : F x * pd (axis i) F x = pd (axis i) F x * F x := (h i).eq
    simp_rw [pd_mul hf hf,hc,mul_add,← mul_assoc,Finset.sum_add_distrib,← Finset.sum_mul,
      hv,zero_mul,add_zero]
  have he := (equation_iff .left (f := fun y => F y*F y) (hf.mul hf)).mp hh
  have eq : (fun y => szegoKernel D ha y * (szegoKernel D ha y * 1)) =ᶠ[𝓝 x]
      toLeft .left n ∘ (fun y => F y*F y) := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    simp only [Function.comp_apply,mul_one,toLeft,F,encode_mul,encode_kernel D ha hy]
  unfold ProductEquation leftD pd
  rw [eq.fderiv_eq]
  exact he

theorem LocalPair.rigid (h : LocalPair U (kernel D ha) G) (hd : 1 < n) (hn : n ≤ 3)
    (hc : IsPreconnected D.inner) (hu : U.Nonempty) (hs : U ⊆ D.inner) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let J := vertical (kernel D ha) G
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  by_cases hunit : ∃ p ∈ U, IsUnit (J p)
  · obtain ⟨p,hp,hj⟩ := hunit
    have ht : ∀ᶠ y in 𝓝 p, IsUnit (J y) :=
      (h.vert_diff hp).continuousAt.eventually (Units.isOpen.mem_nhds hj)
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 p, y ∈ U from h.op.mem_nhds hp).and ht)
    have hsub : ball p r ⊆ U := fun _ hy => (hb hy).1
    have he := h.restrict isOpen_ball hsub
    have hq : Block D ha 1 :=
      ⟨one_ne_zero,transpose_one _,one_mul _,fun _ _ => by rw [one_mul,mul_one]⟩
    refine hq.local_square (by omega) hc (hs hp) ?_
    filter_upwards [ball_mem_nhds p hr] with y hy
    exact square_commuting (hs (hsub hy)) (he.unit_axis hn (by omega) hc
      (hsub.trans hs) isPreconnected_ball (fun _ hv => (hb hv).2) hy)
  · push Not at hunit
    let H := fun y => J y * J y
    have h0 (x) (hx : x ∈ U) : ¬IsUnit (H x) := by
      intro he
      apply hunit x hx
      have eq : J x * (J x * Ring.inverse (H x)) = 1 := by
        rw [← mul_assoc]
        exact Ring.mul_inverse_cancel _ he
      exact (inverse_pair eq).1
    have hh (x) (hx : x ∈ U) : ContinuousAt H x :=
      (h.vert_diff hx).continuousAt.mul (h.vert_diff hx).continuousAt
    obtain ⟨p,hp,z,hz,h₁⟩ := fixed_null hn h.op hu hh
      (fun _ _ => skew_sq (bj _ _)) h0
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 p, y ∈ U from h.op.mem_nhds hp).and h₁)
    have hsub : ball p r ⊆ U := fun _ hy => (hb hy).1
    exact (h.restrict isOpen_ball hsub).null_column hn hd hc (hsub.trans hs) isPreconnected_ball
      (mem_ball_self hr) hz (fun y hy => (hb hy).2)

end RightLow

theorem low_right (D : SmoothDomain (n+1)) (hn : 1 < n) (hn' : n ≤ 3)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    LocalEquation .right D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨p,hp,he⟩
    obtain ⟨r,hr,hb⟩ := Metric.mem_nhds_iff.mp ((show ∀ᶠ y in 𝓝 p, y ∈ D.inner from
      D.isOpen_inner.mem_nhds hp).and he)
    have hs : ball p r ⊆ D.inner := fun _ hy => (hb hy).1
    have h := RightLow.pair_of_kernel (ha := ha) hs isOpen_ball (fun _ hy => (hb hy).2)
    exact h.rigid hn hn' hc ⟨p,mem_ball_self hr⟩ hs
  · rintro ⟨R,hr,he⟩
    have hd : 2 ≤ n+1 := by omega
    exact ⟨a,ha,eventually_of_mem (D.isOpen_inner.mem_nhds ha) fun y hy =>
      ⟨(centre_interior D hd ha hr he).2.1 y hy,centre_equations .right hd ha hr he y hy⟩⟩

theorem low_sides (D : SmoothDomain (n+1)) (hd : n+1 = 3 ∨ n+1 = 4)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) (side : Side) :
    LocalEquation side D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  cases side
  · exact low_left D (by omega) (by omega) hc ha
  · exact low_right D (by omega) (by omega) hc ha

end Para
end Szego.Geometry
