import SzegoDomain.MobiusLift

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

def upper (n : ℕ) := {x : Space (n+1) | 0 < x 0}
def closedUpper (n : ℕ) := {x : Space (n+1) | 0 ≤ x 0}

lemma upper_open : IsOpen (upper n) :=
  isOpen_lt continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0)

lemma upper_closed : IsClosed (closedUpper n) :=
  isClosed_le continuous_const (PiLp.continuous_apply 2 (fun _ : Fin (n+1) => ℝ) 0)

def lineAt (i : Fin (n+1)) (z : Z) (t : ℝ) : W :=
  (euclideanSpaceEquiv (n+1)).symm (i.insertNth (α := fun _ => ℝ) t z)

def splitLine (i : Fin (n+1)) (p : ℝ × (Fin n → ℝ)) := lineAt i p.2 p.1

lemma split_volume (i : Fin (n+1)) : MeasurePreserving (splitLine i) volume volume :=
  measurePreserving_euclideanSpaceEquiv_symm.comp
    (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm

lemma split_embed (i : Fin (n+1)) : MeasurableEmbedding (splitLine i) :=
  (euclideanSpaceEquiv (n+1)).symm.toHomeomorph.measurableEmbedding.comp
    (MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) i).symm.measurableEmbedding

lemma line_coord (i : Fin (n+1)) (z : Z) (t : ℝ) : lineAt i z t i = t := by
  simp [lineAt,← euclideanSpaceEquiv_apply_coord]

lemma line_side {i : Fin (n+1)} (hi : i ≠ 0) (z : Z) (t : ℝ) :
    lineAt i z t 0 = lineAt i z 0 0 := by
  have h : 0 < i := Fin.pos_iff_ne_zero.mpr hi
  simp only [lineAt,← euclideanSpaceEquiv_apply_coord,
    ContinuousLinearEquiv.apply_symm_apply,Fin.insertNth_apply_below h]

lemma line_base (z : Z) : lineAt 0 z 0 = spatial n z := by
  unfold lineAt
  rw [Fin.insertNth_zero']
  rfl

lemma line_deriv (i : Fin (n+1)) (z : Z) (t : ℝ) :
    HasDerivAt (lineAt i z) (axes (n+1) i) t := by
  have he : lineAt i z = fun r => lineAt i z 0 + r • axes (n+1) i := by
    funext r
    ext j
    refine Fin.succAboveCases i ?_ (fun k => ?_) j
    · simp [line_coord,axes]
    · simp [lineAt,axes,← euclideanSpaceEquiv_apply_coord,Fin.succAbove_ne]
  rw [he]
  simpa using (((hasDerivAt_id' t).smul_const (axes (n+1) i)).const_add (lineAt i z 0))

lemma line_lower (i : Fin (n+1)) (z : Z) (t : ℝ) : |t| ≤ ‖lineAt i z t‖ := by
  simpa only [line_coord,Real.norm_eq_abs] using PiLp.norm_apply_le (lineAt i z t) i


end Half
end Covariance
end Para
end Szego.Geometry
