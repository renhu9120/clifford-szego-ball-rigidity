import Szego.Classification
import Szego.Model
import Mathlib.Analysis.Analytic.Uniqueness

/-! The local harmonicity condition of Theorem 3.1(iv), and
its Euclidean specializations in the concrete regular representation. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable [CompleteSpace A]

lemma analytic_pd {f : E → A} {x : E} (h : AnalyticAt ℝ f x) (u : E) :
    AnalyticAt ℝ (pd u f) x :=
  ((ContinuousLinearMap.apply ℝ A u).analyticAt _).comp h.fderiv

theorem propagate_harmonic_inverse {Ω : Set E} {F : E → A}
    (b : Fin d → E) (hc : IsPreconnected Ω) (hf : AnalyticOnNhd ℝ F Ω)
    (hu : ∀ x ∈ Ω, IsUnit (F x))
    (hl : ∃ p ∈ Ω, ∀ᶠ x in 𝓝 p, lap b (Ring.inverse ∘ F) x = 0) :
    ∀ x ∈ Ω, lap b (Ring.inverse ∘ F) x = 0 := by
  obtain ⟨p,hp,h⟩ := hl
  have han : AnalyticOnNhd ℝ (lap b (Ring.inverse ∘ F)) Ω := by
    intro x hx
    have hin := analyticAt_inverse (𝕜 := ℝ) (hu x hx).unit
    rw [(hu x hx).unit_spec] at hin
    have hg := hin.comp (hf x hx)
    exact Finset.analyticAt_fun_sum _ fun i _ => analytic_pd (analytic_pd hg (b i)) (b i)
  have hzero : lap b (Ring.inverse ∘ F) =ᶠ[𝓝 p] (fun _ => 0) := h
  exact fun _ hx => han.eqOn_of_preconnected_of_eventuallyEq analyticOnNhd_const hc hp hzero hx

open Szego.Model
abbrev Space (d : ℕ) := EuclideanSpace ℝ (Fin d)
abbrev axes (d : ℕ) := EuclideanSpace.basisFun (Fin d) ℝ

/-- Use the Euclidean norm for the geometry while keeping the regular action
of each generator on blades. -/
def coords (d : ℕ) : Space d →L[ℝ] Ops d :=
  (position d).comp (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)).toContinuousLinearMap

lemma coords_axis (i : Fin d) : coords d (axes d i) = gamma i := by
  have e : (PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) (axes d i) =
      Pi.basisFun ℝ (Fin d) i := by
    rw [axes, EuclideanSpace.basisFun_apply, Pi.basisFun_apply]
    rfl
  change position d ((PiLp.continuousLinearEquiv 2 ℝ (fun _ : Fin d => ℝ)) (axes d i)) = _
  rw [e,position_axis]

theorem axes_frame (d : ℕ) : Frame (axes d) (coords d) where
  sq i := by
    rw [coords_axis]
    simpa only [position_axis] using (regular_frame d).sq i
  anti i j h := by
    simp only [coords_axis]
    simpa only [position_axis] using (regular_frame d).anti i j h

def axes_pairing (d : ℕ) : Pairing (coords d) (axes d) where
  rev := trans d
  sc := Model.tr d
  rev_mul := transpose_mul
  rev_gen i := by rw [coords_axis, transpose_gamma]
  positive := (regular_pairing d).positive
  definite := (regular_pairing d).definite

local instance instBorel (d : ℕ) : MeasurableSpace (Space d) := borel (Space d)
local instance instBorelSpace (d : ℕ) : BorelSpace (Space d) := ⟨rfl⟩

variable {Ω : Set (Space d)} {a : Space d}
  {μ : Measure (Space d)} [IsFiniteMeasure μ] {ν : Space d → Space d} {σ : ℝ}
  {F : Space d → Ops d}

/-- A nonzero fixed column suffices. A matrix q supported on one input
basis vector is allowed. -/
theorem euclidean_column_ball (hd : 2 < d) (ho : IsOpen Ω)
    (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (wall : Surface Ω μ ν σ d)
    (theory : BoundaryTheory Ω μ ν σ (axes d) (coords d))
    (rep : Reproduces Ω μ a (axes d) (coords d) F)
    (hf : ∀ x ∈ frontier Ω, ContDiffAt ℝ 1 F x)
    {q : Ops d} (hq : q ≠ 0) (hcol : ∀ y ∈ closure Ω, F y * q = F a * q) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have comp := companion_of_boundary (by omega) (axes_frame d) ho ha wall theory rep hf
  exact constant_column_ball hd ho hk ha (axes_frame d) (axes_pairing d)
    wall rep comp hq hcol

/-- Closed-domain inverse rigidity with harmonicity initially on any
nonempty interior neighbourhood. Analyticity of F is an explicit input. -/
theorem euclidean_local_inverse_ball (hd : 2 < d) (ho : IsOpen Ω)
    (hc : IsPreconnected Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (wall : Surface Ω μ ν σ d)
    (theory : BoundaryTheory Ω μ ν σ (axes d) (coords d))
    (rep : Reproduces Ω μ a (axes d) (coords d) F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD (axes d) gamma F x = 0)
    (han : AnalyticOnNhd ℝ F Ω)
    (hi : ∀ x ∈ closure Ω, IsUnit (F x))
    (hl : ∃ p ∈ Ω, ∀ᶠ x in 𝓝 p, lap (axes d) (Ring.inverse ∘ F) x = 0) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have he : coords d ∘ axes d = gamma := funext coords_axis
  exact harmonic_inverse_ball hd ho hk ha (axes_frame d) (axes_pairing d)
    wall theory rep hf (by rwa [he]) hi
    (propagate_harmonic_inverse _ hc han (fun _ hx => hi _ (subset_closure hx)) hl)

end Szego.Geometry
