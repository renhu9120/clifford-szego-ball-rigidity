import SzegoDomain.UnitDatum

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

open NT Covariance
namespace UnitExample
variable {x : Space (n+1)}

def fixedTerm (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (x : W) :=
  conjugate (secondProduct hd ha 1 (includeSmooth D (datum n)) x)

def literalTerm (D : SmoothDomain (n+1)) (ha : (0:W) ∈ D.inner) (x : W) :=
  conjugate (rightInput D ha (datum n) x * Ring.inverse (rightKernel D ha x))

theorem two_values (hd : 2 ≤ n+1) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) (hne : x ≠ 0) :
    fixedTerm hd ha x = barMap n (regPara n x) ∧
    literalTerm D ha x = ‖x‖^(n-1) • barMap n (regPara n x) := by
  have hs := (sphereArea_pos (Nat.succ_pos n)).ne'
  constructor
  · rw [fixedTerm,secondProduct,smooth_right_eq,numerator hd ha he hx,
      unit_mass hd ha he,div_one,sub_zero,smul_mul_assoc,one_mul,inv_smul_smul₀ hs,
      regPara_eq,barMap_eq]
  · rw [literalTerm,numerator hd ha he hx,direct_value hd ha he hx hne,
      smul_mul_assoc,one_mul,← mul_smul,inv_mul_cancel_left₀ hs,← barMap_eq,map_smul]

theorem distinct (hn : 1 < n) (ha : (0:W) ∈ D.inner) (he : D.inner = ball 0 1)
    (hx : x ∈ D.inner) (hne : x ≠ 0) :
    fixedTerm (by omega) ha x ≠ literalTerm D ha x := by
  obtain ⟨h₁,h₂⟩ := two_values (by omega) ha he hx hne
  have hp := norm_pos_iff.mpr hne
  have hu : barMap n (regPara n x) ≠ 0 := by
    intro hz
    have hw := norm_para x
    rw [hz,zero_mul] at hw
    exact (smul_ne_zero (pow_ne_zero 2 hp.ne') (one_ne_zero : (1:Cl n) ≠ 0)) hw.symm
  have hlt : ‖x‖ < 1 := mem_ball_zero_iff.mp (he ▸ hx)
  have hv : ‖x‖^(n-1) < 1 := pow_lt_one₀ hp.le hlt (by omega)
  rw [h₁,h₂]
  intro hh
  exact hv.ne ((smul_left_injective ℝ hu) (hh.symm.trans (one_smul ℝ _).symm))


end UnitExample

end Para
end Szego.Geometry
