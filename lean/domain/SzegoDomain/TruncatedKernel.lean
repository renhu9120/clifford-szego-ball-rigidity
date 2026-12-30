import SzegoDomain.JumpPairBase
import SzegoDomain.PrincipalConstant

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump
open Szego.Model KS NT
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p x y : Space d} {r t s R : ℝ}
variable {f g : Space d → Ops d}

lemma offset_cut_inner (hd : 0 < d) (h : Rolling D.inner D.normal r)
    (hp : p ∈ D.boundary) (hy : y ∈ D.boundary) (hs : 0 < s) (hr : s < r)
    {B : ℝ} (hb : 0 < B) (hn : s+‖p-y‖ ≤ B*s) :
    ‖leftKernel D (offset D s p) y‖ ≤ ‖coords d‖^2 * B^d * approxKernel s p y := by
  have hv := (offset_bounds h hp hy hs hr).1
  have hu := sub_ne_zero.mp (norm_pos_iff.mp (hs.trans_le hv))
  have hw : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have he := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at he
  have hk : ‖cauchy (coords d) d (offset D s p) y‖ ≤ ‖coords d‖ / s^(d-1) := by
    refine (Pole.cauchy_size hd hu).trans (div_le_div_of_nonneg_left (norm_nonneg (coords d))
      (by positivity) (pow_le_pow_left₀ hs.le ?_ _))
    rwa [norm_sub_rev]
  refine (norm_mul_le _ _).trans ((mul_le_mul hk hw (norm_nonneg _) (by positivity)).trans ?_)
  calc
    _ = ‖coords d‖^2 * B^d * (s / (B*s)^d) := by
      rw [mul_pow,show s^d = s^(d-1)*s by rw [← pow_succ,Nat.sub_add_cancel hd]]
      field_simp
    _ ≤ _ := mul_le_mul_of_nonneg_left
      (div_le_div_of_nonneg_left hs.le (by positivity) (pow_le_pow_left₀ (by positivity) hn _))
      (by positivity)

theorem truncated_comparison (D : SmoothDomain d) (hd : 0 < d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ t : ℝ, 0 < t → ∃ s : ℝ, 0 < s ∧ s ≤ 1 ∧
      ∀ p ∈ D.boundary, offset D s p ∉ closure D.inner ∧ ∀ y ∈ D.boundary,
        ‖(away p t).indicator (leftKernel D p) y - leftKernel D (offset D s p) y‖ ≤
          A * approxKernel s p y := by
  obtain ⟨r,h⟩ := smooth_rolling D
  obtain ⟨M,hM⟩ := Metric.isBounded_iff.mp D.isCompact_boundary.isBounded
  let R := min (r/2) 1
  have hR : 0 < R := lt_min (half_pos h.pos) one_pos
  let B := 2 + |M| / R
  have hB : 0 < B := by unfold B;positivity
  let A := max (coneFactor d 1) (‖coords d‖^2 * B^d)
  have ha : 0 ≤ A := (by positivity : 0 ≤ ‖coords d‖^2 * B^d).trans (le_max_right _ _)
  refine ⟨A,ha,fun t ht => ?_⟩
  let s := min t R
  have hs : 0 < s := lt_min ht hR
  have hr : s < r := ((min_le_right t R).trans (min_le_left (r/2) 1)).trans_lt (half_lt_self h.pos)
  refine ⟨s,hs,(min_le_right _ _).trans (min_le_right _ _),fun p hp =>
    ⟨offset_outside h hs hr hp,fun y hy => ?_⟩⟩
  by_cases he : y ∈ away p t
  · have hh : s ≤ ‖p-y‖ := by
      rw [norm_sub_rev]
      exact (min_le_left t R).trans (le_of_lt he)
    rw [indicator_of_mem he,leftKernel,leftKernel,← sub_mul]
    exact (cone_comparison h hs hr le_rfl hp hy (by simpa using hs.le) hh).trans
      (mul_le_mul_of_nonneg_right (le_max_left _ _) (approx_nn hs _ _))
  · rw [indicator_of_notMem he,zero_sub,norm_neg]
    have hu : s + ‖p-y‖ ≤ B*s := by
      rcases le_total t R with ht'|ht'
      · have hz : ‖p-y‖ ≤ t := by rw [norm_sub_rev];exact le_of_not_gt he
        have hh : 0 ≤ |M|/R * t := by positivity
        unfold s B
        rw [min_eq_left ht'];linarith
      · have hz := (hM hp hy).trans (le_abs_self M)
        rw [dist_eq_norm] at hz
        unfold s B
        rw [min_eq_right ht',add_mul,div_mul_cancel₀ _ hR.ne'];linarith
    exact (offset_cut_inner hd h hp hy hs hr hB hu).trans
      (mul_le_mul_of_nonneg_right (le_max_right _ _) (approx_nn hs _ _))


end Szego.Geometry.Jump
