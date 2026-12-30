import SzegoDomain.UnboundedFlux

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

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

def raiseBy (t : ℝ) (x : W) := x + t • north n

lemma raised (ht : 0 < t) (hx : x ∈ closedUpper n) : raiseBy t x ∈ upper n := by
  change 0 < raiseBy t x 0
  simp only [raiseBy,PiLp.add_apply,PiLp.smul_apply,smul_eq_mul,north_time,mul_one]
  exact add_pos_of_nonneg_of_pos hx ht

lemma vertical_cone (hr : 1 < r) (z : Z) (ht : 0 < t) :
    Cone r z (lineAt 0 z t) := by
  constructor
  · change 0 < lineAt 0 z t 0; rwa [line_coord]
  · rw [line_coord,vertical,dist_eq_norm,add_sub_cancel_left,norm_smul,north_unit,
      Real.norm_of_nonneg ht.le,mul_one]
    exact lt_mul_of_one_lt_left ht hr

lemma raise_cone {s : ℝ} (hr : 1 < r) (z : Z) (ht : 0 < t) (hs : 0 ≤ s) :
    Cone r z (raiseBy t (lineAt 0 z s)) := by
  have he : raiseBy t (lineAt 0 z s) = lineAt 0 z (s+t) := by
    rw [raiseBy,vertical,vertical,add_smul,add_assoc]
  rw [he];exact vertical_cone hr _ (add_pos_of_nonneg_of_pos hs ht)

lemma vertical_approach (hr : 1 < r) (z : Z) :
    Tendsto (fun j => raiseBy (scaleTime j) (plane z)) atTop (approach r z) := by
  have hh := tendsto_nhdsWithin_iff.mp scale_limit
  refine tendsto_nhdsWithin_iff.mpr ⟨?_,Eventually.of_forall fun j => ?_⟩
  · have he := (tendsto_const_nhds (x := plane z)).add
      (hh.1.smul (tendsto_const_nhds (x := north n)))
    rw [zero_smul,add_zero] at he
    exact he
  · change Cone r z (raiseBy (scaleTime j) (plane z))
    rw [show raiseBy (scaleTime j) (plane z) = lineAt 0 z (scaleTime j) from (vertical _ _).symm]
    exact vertical_cone hr z (scale_pos _)

lemma raised_left (ht : 0 < t) (h : Trace .left r f g) (hx : x ∈ closedUpper n) :
    ContDiffAt ℝ 1 (f ∘ raiseBy t) x ∧ equation .left (f ∘ raiseBy t) x := by
  obtain ⟨hf,he⟩ := h.1 _ (raised ht hx)
  have hd : HasFDerivAt (raiseBy t) (ContinuousLinearMap.id ℝ W) x :=
    (hasFDerivAt_id (𝕜 := ℝ) x).add_const _
  refine ⟨hf.comp x (contDiffAt_id.add contDiffAt_const),?_⟩
  have hu := ((hf.differentiableAt one_ne_zero).hasFDerivAt.comp x hd).fderiv
  rw [ContinuousLinearMap.comp_id] at hu
  change DL _ _ = 0
  simp only [DL,leftD,pd,hu]
  exact he

lemma size_square (hn : 0 < n) : MemLp (fun z : Fin n → ℝ => size (plane z)^n) 2 := by
  simpa only [mul_one] using scaled_mem hn (memLp_const (1:ℝ))

lemma raised_bound (hr : 1 < r) (h : Trace .left r f g) :
    ∃ u : (Fin n → ℝ) → ℝ, MemLp u 2 ∧ (∀ z, 0 ≤ u z) ∧
      ∀ᵐ z, ∀ t : ℝ, 0 < t → ∀ s : ℝ, 0 ≤ s →
        ‖f (raiseBy t (lineAt 0 z s))‖ ≤ u z := by
  obtain ⟨u,hu,he⟩ := h.2.1
  exact ⟨_,hu.norm,fun z => norm_nonneg _,he.mono fun z hz t ht s hs =>
    (hz _ (raise_cone hr z ht hs)).trans (le_abs_self _)⟩


end Half
end Covariance
end Para
end Szego.Geometry
