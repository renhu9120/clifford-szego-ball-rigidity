import SzegoDomain.Ellipsoid

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Perturb

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {e : ℝ} {y : Space d}

variable {A : Space d →L[ℝ] Space d}

lemma ell_radius (h : Form A) (hx : x ∈ (ellipsoid A h).boundary) : ‖x‖ ≤ 1 := by
  change ‖x‖^2 + ⟪A x,x⟫ - 1 = 0 at hx
  nlinarith [h.pos x]

lemma ell_raw (h : Form A) (he : ‖A‖ ≤ 1/4) :
    Raw (ellipsoid A h) ‖A‖ (ellNormal A) := by
  have hu (y : V) : |⟪A y,y⟫| ≤ ‖A‖*‖y‖^2 := by
    rw [sq,← mul_assoc]
    exact (abs_real_inner_le_norm _ _).trans
      (mul_le_mul_of_nonneg_right (A.le_opNorm y) (norm_nonneg _))
  refine ⟨norm_nonneg A,he,?_,fun _ hx => ell_unit_normal h hx,?_,?_,?_⟩
  · intro y hy
    have hr := ell_radius h hy
    have hh : ‖y‖^2 ≤ 1 := by nlinarith [norm_nonneg y]
    change ‖y‖^2 + ⟪A y,y⟫ - 1 = 0 at hy
    rw [abs_of_nonpos (sub_nonpos.mpr hr)]
    nlinarith [(le_abs_self _).trans (hu y),mul_le_of_le_one_right (norm_nonneg A) hh,
      mul_le_of_le_one_right (norm_nonneg y) hr]
  · intro y hy
    rw [ellNormal,add_sub_cancel_left]
    exact (A.le_opNorm _).trans (mul_le_of_le_one_right (norm_nonneg A) (ell_radius h hy))
  · intro x _ y _
    rw [ellNormal,ellNormal,add_sub_cancel_left,add_sub_cancel_left,← map_sub]
    exact A.le_opNorm _
  · intro x hx y hy
    change ‖x‖^2 + ⟪A x,x⟫ - 1 = 0 at hx
    change ‖y‖^2 + ⟪A y,y⟫ - 1 = 0 at hy
    have hh : 2*⟪ellNormal A x,x-y⟫ - ‖x-y‖^2 = ⟪A (x-y),x-y⟫ := by
      rw [ellNormal,inner_add_left,inner_sub_right,inner_sub_right,
        real_inner_self_eq_norm_sq,norm_sub_sq_real,map_sub,inner_sub_left,
        inner_sub_right,inner_sub_right,h.sym y x,real_inner_comm (A x) y]
      linarith
    rw [hh]
    exact hu _

theorem ellipsoid_units (n : ℕ) (hn : 0 < n) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ (A : Space (n+1) →L[ℝ] Space (n+1)) (h : Form A),
      ‖A‖ < ε → BothUnits (ellipsoid A h) (ell_zero h) := by
  obtain ⟨δ,hδ,h⟩ := both_units n hn
  refine ⟨min (1/44) (δ/22),by positivity,fun A hA ha => ?_⟩
  obtain ⟨h₁,h₂⟩ := lt_min_iff.mp ha
  exact h _ _ _ ((ell_raw hA (by linarith)).round (by linarith)) (by linarith)


end Szego.Geometry.Perturb
