import SzegoDomain.PlaneProductsBoundary
import SzegoDomain.AngularUniqueness

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Plane.Products
open KS NT Covariance Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : SmoothDomain 2} {x : Space 2}
variable {f g : Space 2 → Cl 1} {side : Side}

variable {a : Space 2} {ha : a ∈ Ω.inner}
variable {A B : Space 2 → Cl 1}


/-- Angular uniqueness for planar Clifford fields. Only the cone of aperture
two is used, and no size hypothesis is imposed in the interior. -/
theorem angular_zero (hf : ∀ y ∈ Ω.inner, ContDiffAt ℝ 1 f y)
    (he : ∀ y ∈ Ω.inner, equation side f y)
    (hz : ∀ᵐ p ∂Ω.surfaceMeasure, Tendsto f (coneFilter Ω p 2) (𝓝 0)) :
    EqOn f (fun _ => 0) Ω.inner := by
  have hc : ContinuousOn (modulus ∘ f) Ω.inner :=
    modulus_continuous.comp_continuousOn (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
  have hu : ∀ᵐ p ∂Ω.surfaceMeasure, Tendsto (modulus ∘ f) (coneFilter Ω p 2) (𝓝 0) := by
    filter_upwards [hz] with p hp
    have h := (modulus_continuous.tendsto _).comp hp
    rwa [(modulus_zero _).mpr rfl] at h
  have hh := Angular.uniqueness hc (fun _ _ => modulus_nonneg _)
    (fun y hy h => log_modulus hf he hy h.ne') hu
  exact fun y hy => (modulus_zero _).mp (hh hy)

lemma Holomorphic.zero (hf : Holomorphic Ω f) (hz : ZeroBoundary Ω f) :
    EqOn f (fun _ => 0) Ω.inner :=
  angular_zero (side := .left) (fun _ hy => (hf _ hy).1) (fun _ hy => (hf _ hy).2)
    (hz.mono fun _ h => h 2 (by norm_num))

theorem first_multiplier (ht : inverseTrace Ω (leftBoundary Ω ha) A)
    (hh : ∀ φ : Data 1, ∀ x ∈ Ω.inner, solvesLaplace (fun y => A y * leftInput Ω ha φ y) x) :
    ∀ x ∈ Ω.inner, IsUnit (kernel Ω ha x) ∧ Ring.inverse (kernel Ω ha x) = A x := by
  have hp := (Affine.split_first (by decide : 0 < 1) (units_of_trace ht) hh).2
  have he := (first_holo ha (products_iff.1.mp hp)).zero (first_zero ht)
  exact fun _ hx => first_exact he hx

theorem first_nonvanishing (h : First Ω ha) :
    ∀ x ∈ Ω.inner, kernel Ω ha x ≠ 0 := by
  obtain ⟨A,ht,hh⟩ := h
  exact fun x hx => (first_multiplier ht hh x hx).1.ne_zero

theorem admissible_exact (h : Admissible Ω ha A B) :
    (∀ x ∈ Ω.inner, IsUnit (kernel Ω ha x) ∧ Ring.inverse (kernel Ω ha x) = A x) ∧
    (∀ x ∈ Ω.inner, x ≠ a → IsUnit (rightKernel Ω ha x) ∧
      Ring.inverse (rightKernel Ω ha x) = B x) ∧ B a = 0 := by
  obtain ⟨_,_,h₁,h₂,h₃,h₄⟩ := admissible_case h
  have he := h₁.zero h₂
  have hh := h₃.zero h₄
  exact ⟨fun _ hx => first_exact he hx,fun _ hx hn => second_exact hh hx hn,second_at hh⟩

theorem both_nonvanishing (h : Both Ω ha) :
    (∀ x ∈ Ω.inner, kernel Ω ha x ≠ 0) ∧
    (∀ x ∈ Ω.inner, x ≠ a → rightKernel Ω ha x ≠ 0) := by
  obtain ⟨A,B,h⟩ := h
  obtain ⟨hl,hr,_⟩ := admissible_exact (A := A) (B := B) h
  exact ⟨fun x hx => (hl x hx).1.ne_zero,fun x hx hn => (hr x hx hn).1.ne_zero⟩

theorem admissible_unique {A' B' : V → Cl 1} (h : Admissible Ω ha A B)
    (h' : Admissible Ω ha A' B') :
    EqOn A A' Ω.inner ∧ EqOn B B' Ω.inner := by
  obtain ⟨hl,hr,hb⟩ := admissible_exact h
  obtain ⟨hl',hr',hb'⟩ := admissible_exact h'
  refine ⟨fun x hx => (hl x hx).2.symm.trans (hl' x hx).2,fun x hx => ?_⟩
  by_cases hn : x = a
  · subst x
    exact hb.trans hb'.symm
  · exact (hr x hx hn).2.symm.trans (hr' x hx hn).2


end Szego.Geometry.Para.Plane.Products
