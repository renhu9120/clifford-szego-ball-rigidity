import SzegoDomain.ProductEnergy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- Interior uniqueness from boundary multiplication of an L² class. -/
theorem harmonic_trace (D : SmoothDomain d) (hd : 0 < d)
    {a : V} {ha : a ∈ D.inner} {U : V → Ops d} (red : Reduced D ha U) :
    ∀ x ∈ D.inner, U x * szegoKernel D ha x = 1 := by
  obtain ⟨δ,hδ,hc⟩ := collar_product D hd red
  intro x hx
  have hn : 0 < -D.ρ x := neg_pos.mpr hx
  have hsmall : ∀ᶠ t in 𝓝[>] (0 : ℝ), 0 < t ∧ t < δ ∧ t < -D.ρ x := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ),
      mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hn)] with t ht h1 h2
    exact ⟨ht,h1,h2⟩
  obtain ⟨t,⟨P,hP⟩,ht,hδ',hx'⟩ := ((shifted_domain D).and hsmall).exists
  have hpos : 0 < t := ht
  have hlt : t < δ := hδ'
  have hin : x ∈ P.inner := by
    change P.ρ x < 0
    rw [hP]
    linarith [show t < -D.ρ x from hx']
  have hs : closure P.inner ⊆ D.inner := by
    rw [P.closure_inner,hP]
    exact fun y hy => show D.ρ y < 0 from lt_of_lt_of_le (lt_add_of_pos_right _ hpos) hy
  let v := fun y => U y * szegoKernel D ha y
  have hv (y) (hy : y ∈ closure P.inner) : ContDiffAt ℝ 2 v y :=
    red.smooth.contDiffAt.mul ((szego_interior D hd ha (hs hy)).1.of_le (by simp))
  have hz (y) (hy : y ∈ P.inner) : lap (axes d) v y = 0 :=
    red.products (szegoTrace D ha) y (hs (subset_closure hy))
  let i : Fin d := ⟨0,hd⟩
  have hi : innerSL ℝ (axes d i) (axes d i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,(axes d).orthonormal.1 i,one_pow]
  refine dirichlet_constant (b := ⇑(axes d)) (f := v) P.isOpen_inner
    P.isCompact_closure_inner _ i hi (fun y hy => (hv y hy).continuousAt.continuousWithinAt)
    (fun y hy => hv y (subset_closure hy)) hz ?_ (subset_closure hin)
  intro y hy
  apply hc y (hs (frontier_subset_closure hy))
  rw [P.frontier_inner] at hy
  change P.ρ y = 0 at hy
  rw [hP] at hy
  linarith

theorem first_iff_centre {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner) :
    firstCondition D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · intro h
    obtain ⟨U,red⟩ := first_reduction D hn hc ha h
    exact reduced_ball D (by omega) ha red (harmonic_trace D (Nat.succ_pos _) red)
  · rintro ⟨R,hr,he⟩
    exact first_centre D (by omega) ha hr he

theorem sum_iff_centre {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner) :
    sumCondition D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  refine ⟨fun h => (first_iff_centre D hn hc ha).mp
    (sum_implies_first D (Nat.succ_pos _) ha h),?_⟩
  rintro ⟨R,hr,he⟩
  exact sum_centre D hn hc ha hr he

end Szego.Geometry
