import SzegoDomain.CayleyFlux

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

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

lemma plane_cont : Continuous (plane (n := n)) := (spatial n).continuous_of_finiteDimensional

lemma chart_cont : Continuous (chart (n := n)) := continuous_iff_continuousAt.mpr fun z =>
  (cayley_reg (plane_mem z)).continuousAt.comp plane_cont.continuousAt

lemma area_pos (z : Z) : 0 < areaWeight z := pow_pos (weight_pos (plane_mem z)) _

lemma area_cont : Continuous (areaWeight (n := n)) := by
  have hc : Continuous (fun z : Fin n → ℝ => move (plane z)) :=
    continuous_const.add plane_cont
  exact ((hc.norm.pow 2).inv₀ fun z =>
    pow_ne_zero 2 (norm_ne_zero_iff.mpr (move_ne (plane_mem z)))).pow _

lemma plane_lower (z : Z) : ‖z‖ ≤ ‖move (plane z)‖ := by
  apply (pi_norm_le_iff_of_nonneg (norm_nonneg _)).mpr
  intro i
  have he : move (plane z) i.succ = z i := by
    simp [move,plane,spatial,north,axes,Fin.succ_ne_zero]
  rw [← he]
  exact PiLp.norm_apply_le _ _

lemma area_decay (z : Z) :
    areaWeight z ≤ (2:ℝ)^(2*n) * (1+‖z‖)^(-((2*n : ℕ) : ℝ)) := by
  have he := move_lower (plane_mem z)
  have hn := plane_lower z
  have hp := one_pos.trans_le he
  have hu : ‖move (plane z)‖⁻¹ ≤ 2 * (1+‖z‖)⁻¹ := by
    rw [inv_le_iff_one_le_mul₀ hp,← div_eq_mul_inv,
      div_mul_eq_mul_div,le_div_iff₀ (by positivity)]
    linarith
  rw [areaWeight,weight,← inv_pow,← pow_mul,Real.rpow_neg (by positivity),
    Real.rpow_natCast,← inv_pow,← mul_pow]
  exact pow_le_pow_left₀ (by positivity) hu _

lemma area_integrable (hn : 0 < n) : Integrable (areaWeight (n := n)) := by
  have he : (Module.finrank ℝ (Fin n → ℝ) : ℝ) < ((2*n : ℕ) : ℝ) := by
    rw [Module.finrank_pi,Fintype.card_fin];exact_mod_cast (show n < 2*n by omega)
  have hi := (integrable_one_add_norm (μ := volume) he).const_mul ((2:ℝ)^(2*n))
  refine hi.mono' area_cont.aestronglyMeasurable (Eventually.of_forall fun z => ?_)
  rw [Real.norm_of_nonneg (area_pos _).le];exact area_decay z

def weightedPlane (n : ℕ) : Measure (Fin n → ℝ) :=
  volume.withDensity (fun z => ENNReal.ofReal (areaWeight z))

lemma finite_plane (hn : 0 < n) : IsFiniteMeasure (weightedPlane n) :=
  isFiniteMeasure_withDensity_ofReal (area_integrable hn).hasFiniteIntegral

lemma plane_integral {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] (g : (Fin n → ℝ) → E) :
    (∫ z, g z ∂weightedPlane n) = ∫ z, areaWeight z • g z := by
  rw [weightedPlane,integral_withDensity_eq_integral_toReal_smul
    area_cont.measurable.ennreal_ofReal (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  simp only [ENNReal.toReal_ofReal (area_pos _).le]


end Half
end Covariance
end Para
end Szego.Geometry
