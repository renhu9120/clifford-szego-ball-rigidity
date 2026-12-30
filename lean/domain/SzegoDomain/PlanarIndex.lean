import SzegoDomain.PlanarIndexAdd

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open Counting
variable {c : ℂ} {H : Space 2 → ℂ}

variable {f g : Space 2 → ℝ}

variable {G : Space 2 → ℂ}

lemma order_away (hg : Counted Ω G) {y : E} (hy : y ∈ Ω.inner) (hne : y ≠ x) (m : ℕ) :
    order (powerFactor x m * G) y = order G y := by
  have he : ((powerFactor x m * G) ∘ point) = (powerFactor x m ∘ point) * (G ∘ point) := rfl
  have hp : analyticOrderAt (powerFactor x m ∘ point) (point.symm y) = 0 := by
    apply analyticOrderAt_eq_zero.mpr
    right
    rw [Function.comp_apply,LinearIsometryEquiv.apply_symm_apply]
    exact powerFactor_ne hne m
  unfold order analyticOrderNatAt
  rw [he,analyticOrderAt_mul (powerFactor_analytic _ _ _)
    (analytic_coordinates hg.hol _ ((mem_domain_iff _).mpr hy)),hp,zero_add]

lemma count_aux (s : Finset E) (h : Counted Ω H)
    (hz : ∀ y, y ∈ s ↔ y ∈ zeros Ω H) :
    (∫ y, logFlux Ω H y ∂Ω.surfaceMeasure) =
      (2*sphereArea 2) * ((∑ y ∈ s, order H y : ℕ) : ℝ) := by
  classical
  induction s using Finset.induction_on generalizing H with
  | empty =>
    have hn (y) (hy : y ∈ closure Ω.inner) : H y ≠ 0 := by
      by_cases hi : y ∈ Ω.inner
      · exact fun he => Finset.notMem_empty y ((hz y).mpr ⟨hi,he⟩)
      have hw : y ∈ Ω.boundary := by
        rw [← Ω.frontier_inner,Ω.isOpen_inner.frontier_eq];exact ⟨hy,hi⟩
      exact h.boundary _ hw
    rw [logFlux_zero h.regular h.hol hn,Finset.sum_empty,Nat.cast_zero,mul_zero]
  | @insert x s hx ih =>
    have hh := (hz x).mp (Finset.mem_insert_self _ _)
    obtain ⟨G,hg,hG,he⟩ := h.peel hh
    have hv (y : E) : y ∈ s ↔ y ∈ zeros Ω G := by
      by_cases hn : y = x
      · subst y
        exact iff_of_false hx (fun hz => hG hz.2)
      have hu := hz y
      rw [Finset.mem_insert,or_iff_right hn] at hu
      exact hu.trans (by
        change (y ∈ Ω.inner ∧ H y = 0) ↔ (y ∈ Ω.inner ∧ G y = 0)
        rw [he,Pi.mul_apply,mul_eq_zero,or_iff_right (powerFactor_ne hn _)])
    have ht : (∑ y ∈ s, order H y) = ∑ y ∈ s, order G y := by
      refine Finset.sum_congr rfl fun y hy => ?_
      have hn : y ≠ x := fun e => hx (e ▸ hy)
      exact (congrArg (fun k => order k y) he).trans
        (order_away hg ((hv y).mp hy).1 hn _)
    rw [peel_integral hh.1 hg he,ih hg hv,Finset.sum_insert hx,ht,Nat.cast_add]
    ring

theorem Counted.index (h : Counted Ω H) :
    (∫ y, logFlux Ω H y ∂Ω.surfaceMeasure) = (2*sphereArea 2) * (zeroCount h : ℝ) :=
  count_aux _ h (fun _ => h.finite.mem_toFinset)

theorem Counted.zero_iff (h : Counted Ω H) :
    zeroCount h = 0 ↔ ∀ x ∈ Ω.inner, H x ≠ 0 := by
  constructor
  · intro hz x hx he
    have hm : x ∈ zeros Ω H := ⟨hx,he⟩
    have hh := Finset.single_le_sum (f := order H) (fun y _ => Nat.zero_le _)
      (h.finite.mem_toFinset.mpr hm)
    exact (h.order_pos hm).not_ge (hh.trans_eq hz)
  · intro he
    have hz : h.finite.toFinset = ∅ :=
      Finset.eq_empty_of_forall_notMem fun x hx =>
        let hm := h.finite.mem_toFinset.mp hx
        he x hm.1 hm.2
    rw [zeroCount,hz,Finset.sum_empty]


end Szego.Geometry.Para.Plane
