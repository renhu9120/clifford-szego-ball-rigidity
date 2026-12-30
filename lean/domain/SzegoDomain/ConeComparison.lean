import SzegoDomain.PoissonMaximal

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

def InCone (D : SmoothDomain d) (a : ℝ) (p x : V) :=
  x ∈ D.inner ∧ dist x p < a * infDist x D.boundary

def coneFactor (d : ℕ) (A : ℝ) :=
  ‖coords d‖ * (1+2*d) * (A+1) * (A+2)^d * ‖coords d‖

lemma cone_comparison {r t A : ℝ} (s : Rolling D.inner D.normal r) (ht : 0 < t)
    (hr : t < r) (ha : 1 ≤ A) {x p y : V} (hp : p ∈ D.boundary) (hy : y ∈ D.boundary)
    (hx : ‖x-p‖ ≤ A*t) (hm : t ≤ ‖x-y‖) :
    ‖(cauchy (coords d) d x y - cauchy (coords d) d (offset D t p) y) * normalMatrix D y‖ ≤
      coneFactor d A * approxKernel t p y := by
  have ha' : 0 < A := by linarith
  let z := offset D t p
  have hz : ‖z-p‖ = t := by
    unfold z offset
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,D.norm_normal_of_mem_boundary hp,mul_one]
  have h1 : ‖x-z‖ ≤ (A+1)*t := by
    have h := norm_sub_le_norm_sub_add_norm_sub x p z
    rw [norm_sub_rev p z,hz] at h
    linarith
  have h2 : (t+‖p-y‖)/(A+2) ≤ ‖y-x‖ := by
    rw [div_le_iff₀ (by positivity),norm_sub_rev y x]
    have h := norm_sub_le_norm_sub_add_norm_sub p x y
    rw [norm_sub_rev p x] at h
    nlinarith
  have h3 : (t+‖p-y‖)/(A+2) ≤ ‖y-z‖ := by
    obtain ⟨h,h',_⟩ := offset_bounds s hp hy ht hr
    rw [div_le_iff₀ (by positivity),norm_sub_rev y z]
    unfold z
    nlinarith [norm_nonneg (offset D t p-y)]
  have hn : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have h := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at h
  have he := fundamental_bound h1 (by positivity : 0 < (t+‖p-y‖)/(A+2)) h2 h3
  refine (norm_mul_le _ _).trans ((mul_le_mul he hn (norm_nonneg _) (by positivity)).trans_eq ?_)
  rw [div_pow,one_div_div,coneFactor,approxKernel]
  ring

lemma cone_scale (D : SmoothDomain d) {r a : ℝ} (hr : 0 < r) (ha : 1 < a) :
    ∃ A : ℝ, 1 ≤ A ∧ ∀ p ∈ D.boundary, ∀ x, InCone D a p x →
      ∃ t : ℝ, 0 < t ∧ t < r ∧ t ≤ 1 ∧ ‖x-p‖ ≤ A*t ∧ ∀ y ∈ D.boundary, t ≤ ‖x-y‖ := by
  obtain ⟨M,hM⟩ := isBounded_iff.mp D.isCompact_closure_inner.isBounded
  let R := min (r/2) 1
  have hR : 0 < R := by unfold R;positivity
  let A := max a (M/R)
  have hA : 1 ≤ A := ha.le.trans (le_max_left _ _)
  refine ⟨A,hA,?_⟩
  intro p hp x hx
  let t := min (infDist x D.boundary) R
  have hx' : x ∉ D.boundary := (show D.ρ x < 0 from hx.1).ne
  have h0 : 0 < infDist x D.boundary :=
    (D.isCompact_boundary.isClosed.notMem_iff_infDist_pos ⟨p,hp⟩).mp hx'
  have ht : 0 < t := lt_min h0 hR
  have hl : t ≤ R := min_le_right _ _
  refine ⟨t,ht,lt_of_le_of_lt (hl.trans (min_le_left _ _)) (by linarith),
    hl.trans (min_le_right _ _),?_,fun y hy => ?_⟩
  · rw [← dist_eq_norm]
    rcases le_total (infDist x D.boundary) R with h|h
    · unfold t
      rw [min_eq_left h]
      exact hx.2.le.trans (mul_le_mul_of_nonneg_right (le_max_left _ _) h0.le)
    · unfold t
      rw [min_eq_right h]
      exact (hM (subset_closure hx.1) (wall_closure D hp)).trans
        ((div_le_iff₀ hR).mp (le_max_right _ _))
  · rw [← dist_eq_norm]
    exact (min_le_left _ _).trans (infDist_le_dist_of_mem hy)

end Szego.Geometry.NT
