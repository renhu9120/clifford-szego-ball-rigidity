import SzegoDomain.ComplexPlaneHolomorphic

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open NT
variable {F G A B φ : Space 2 → Cl 1} {s : Side} {r : ℝ}

lemma projection_regular (hr : 1 < r) (h : HardyProjection s Ω r φ G F) (hx : x ∈ Ω.inner) :
    ContDiffAt ℝ 2 F x := by
  have he : (fromLeft s 1) ∘ (toLeft s 1 ∘ F) = F := funext fun _ => from_to _ _
  have ha := (h.2.2.1.to_pair hr).analytic (by decide) h.2.1 x hx
  exact he ▸ ((fromLeft s 1).contDiff.contDiffAt.comp x
    (ha.contDiffAt (n := 2)))

lemma projected_product (hr : 1 < r) (h : HardyProjection s Ω r φ G F)
    (ha : ContDiffOn ℝ ∞ A (closure Ω.inner)) (he : ∀ x ∈ Ω.inner, equation .left A x)
    (hx : x ∈ Ω.inner) : solvesLaplace (fun y => A y * F y) x := by
  have hs (y) (hy : y ∈ Ω.inner) : ContDiffAt ℝ 2 A y :=
    (ha.contDiffAt (mem_of_superset (Ω.isOpen_inner.mem_nhds hy) subset_closure)).of_le (by simp)
  refine equation_harmonic .left ((hs x hx).mul (projection_regular hr h hx)) ?_
  filter_upwards [Ω.isOpen_inner.mem_nhds hx] with y hy
  exact mono_product ((hs _ hy).differentiableAt (by norm_num))
    ((projection_regular hr h hy).differentiableAt (by norm_num)) (he _ hy)
    (to_left (h.2.2.1.1 _ hy).2)

lemma ZeroFree.products (h : ZeroFree hp) (u : SquareData Ω) (hx : x ∈ Ω.inner) :
    solvesLaplace (fun y => leftInv hp y * leftSquare (by decide) hp u y) x ∧
    solvesLaplace (fun y => conjugate (rightSquare (by decide) hp u y * rightInv hp y)) x := by
  have hr : (1:ℝ) < 2 := by norm_num
  obtain ⟨h₁,h₂⟩ := nt_numerators (n := 1) (by decide) hp hr u
  have hL := projected_product hr h₁ h.smooth.1 (fun _ hy => (h.mono hy).1) hx
  have hR := projected_product hr h₂ h.smooth.2 (fun _ hy => (h.mono hy).2) hx
  refine ⟨hL,?_⟩
  rw [show (fun y => conjugate (rightSquare (by decide) hp u y * rightInv hp y)) =
    barMap 1 ∘ (fun y => rightInv hp y * rightSquare (by decide) hp u y) by
      funext y
      rw [Function.comp_apply,barMap_eq,comm]]
  exact solves_map (barMap 1) hR

lemma ZeroFree.sum (h : ZeroFree hp) (u : SquareData Ω) (hx : x ∈ Ω.inner) :
    solvesLaplace (fixedField (by decide) hp (leftInv hp) (rightInv hp) u) x := by
  obtain ⟨h₁,h₂⟩ := h.products u hx
  refine ⟨h₁.1.add h₂.1,?_⟩
  unfold fixedField
  rw [lap_add_algebra h₁.1 h₂.1,h₁.2,h₂.2,add_zero]

lemma ZeroFree.traces (h : ZeroFree hp) :
    inverseTrace Ω (leftBoundary Ω hp) (leftInv hp) ∧
    inverseTrace Ω (rightBoundary Ω hp) (rightInv hp) := by
  constructor
  · filter_upwards [Ω.ae_mem_boundary,closed_trace Ω (by decide) hp] with y hy ht
    have hh := wall_closure _ hy
    refine ⟨leftInv hp y,?_,fun r _ =>
      (h.smooth.1.continuousOn y hh).tendsto.mono_left
        ((cone_inside _ _ r).trans (nhdsWithin_mono _ subset_closure))⟩
    rw [← ht]
    exact Ring.inverse_mul_cancel _ (unit_iff _ |>.mpr (h.1 _ hh))
  · filter_upwards [Ω.ae_mem_boundary,wallL_trace hp] with y hy ht
    have hh := wall_closure _ hy
    refine ⟨rightInv hp y,?_,fun r _ =>
      (h.smooth.2.continuousOn y hh).tendsto.mono_left
        ((cone_inside _ _ r).trans (nhdsWithin_mono _ subset_closure))⟩
    rw [← ht,rightInv_eq hp (not_pole hp hy)]
    exact Ring.inverse_mul_cancel _ (unit_iff _ |>.mpr (h.wallL_ne hh (not_pole hp hy)))

theorem ZeroFree.admissible (h : ZeroFree hp) :
    Admissible Ω hp (leftInv hp) (rightInv hp) := by
  refine ⟨h.traces.1,h.traces.2,fun u y hy => ?_⟩
  rw [← smooth_left_eq (by decide),← smooth_right_eq (by decide)]
  exact h.sum (includeSmooth Ω u) hy

theorem ZeroFree.first (h : ZeroFree hp) : First Ω hp := by
  refine ⟨leftInv hp,h.traces.1,fun u y hy => ?_⟩
  simpa only [smooth_left_eq] using (h.products (includeSmooth Ω u) hy).1


end Szego.Geometry.Para.Plane
