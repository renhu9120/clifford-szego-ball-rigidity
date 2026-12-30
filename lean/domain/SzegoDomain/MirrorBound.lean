import SzegoDomain.MirrorDifference

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}
variable {p y : Space d} {r t : ℝ}

lemma mirror_bound (hd : 2 ≤ d) (s : Rolling D.inner D.normal r) (h : Near D a p)
    (hr : ‖a-p‖ < r) (hy : y ∈ D.boundary) :
    ‖cauchyDatum D a y - mirror D p ‖a-p‖ y‖ ≤
      (mirrorFactor d r / sphereArea d) * (1/(‖a-p‖+‖p-y‖)^(d-2)) := by
  let t := ‖a-p‖
  let R := t+‖p-y‖
  let z := offset D t p
  have hp : 0 < t := h.pos
  have hR : 0 < R := by unfold R;positivity
  have hr' := s.pos
  obtain ⟨ha,hb,_⟩ := near_geometry h hy
  obtain ⟨hz,hz',_⟩ := offset_bounds s h.2.1 hy h.pos hr
  rw [norm_sub_rev (offset _ _ p) y] at hz hz'
  have hx : R/3 ≤ ‖y-a‖ := by unfold R t;linarith
  have hw : R/3 ≤ ‖y-z‖ := by unfold R t z;linarith
  have h₁ : 1/‖y-a‖^d ≤ 3^d / R^d := by
    refine (one_div_le_one_div_of_le (pow_pos (show 0 < R/3 by positivity) d)
      (pow_le_pow_left₀ (by positivity) hx d)).trans_eq ?_
    rw [div_pow,one_div_div]
  let M := ‖coords d‖^2*r⁻¹ + 2*(2*r)⁻¹*‖(1:Ops d)‖
  have hM : 0 ≤ M := by unfold M;positivity
  have h₂ := gap_either (distance_gap s h hy hr) (show 0 < R/3 by positivity) hx hw d
  rw [abs_sub_comm,div_pow,one_div_div] at h₂
  have hn : ‖normalMatrix D p‖ ≤ ‖coords d‖ := by
    have ht := (coords d).le_opNorm (D.normal p)
    rwa [D.norm_normal_of_mem_boundary h.2.1,mul_one] at ht
  have hd' : 0 < d := by omega
  have hσ := sphereArea_pos hd'
  rw [div_mul_eq_mul_div,le_div_iff₀' hσ,← Real.norm_of_nonneg hσ.le,← norm_smul,
    mirror_identity hd' D s h]
  refine (norm_add_le _ _).trans ?_
  change _ ≤ mirrorFactor d r * (1/R^(d-2))
  have he : 1/R^(d-2) = R^2/R^d := by
    rw [show R^d = R^(d-2)*R^2 by rw [← pow_add,Nat.sub_add_cancel hd]]
    field_simp
  rw [mirrorFactor,he,add_mul,norm_smul,norm_smul,Real.norm_of_nonneg (by positivity),
    Real.norm_eq_abs]
  apply add_le_add
  · refine (mul_le_mul h₁ (mirror_numer s h hy) (norm_nonneg _) (by positivity)).trans_eq ?_
    unfold R t
    ring
  · refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
      (mul_le_mul ((coords d).le_opNorm _) hn (norm_nonneg _) (by positivity)))
      (abs_nonneg _)).trans ?_
    have H := mul_le_mul_of_nonneg_right h₂ (sq_nonneg ‖coords d‖)
    have hc : ‖p-y‖^2 ≤ R^2 := pow_le_pow_left₀ (norm_nonneg _) (le_add_of_nonneg_left hp.le) _
    refine le_trans (le_of_eq ?_) (H.trans ?_)
    · ring
    · have h' := mul_le_mul_of_nonneg_left hc (by positivity :
        0 ≤ (2*d:ℝ)*(2*(2*r)⁻¹)*(3^d/R^d)*‖coords d‖^2)
      convert h' using 1 <;> ring

end Szego.Geometry.Pole
