import SzegoDomain.DirectInverse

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

lemma near_direction (s : Rolling D.inner D.normal r) (h : Near D a p) :
    a-p = -(‖a-p‖ • D.normal p) := by
  have hp : p ∈ frontier D.inner := by rw [D.frontier_inner]; exact h.2.1
  have hd : Disjoint (ball a ‖a-p‖) (ball (p+r • D.normal p) r) :=
    Set.disjoint_left.mpr fun _ hy hz => s.outer_ball p hp hz (subset_closure (h.ball_in hy))
  have h1 := (disjoint_ball_ball_iff h.pos s.pos).mp hd
  rw [dist_eq_norm,← sub_sub] at h1
  have hr := s.pos
  have h2 := pow_le_pow_left₀ (by positivity) h1 2
  rw [norm_sub_sq_real,real_inner_smul_right,norm_smul,Real.norm_of_nonneg hr.le,
    s.unit _ hp,mul_one] at h2
  have hi : ⟪a-p,D.normal p⟫ ≤ -‖a-p‖ := by
    apply le_of_mul_le_mul_left _ hr
    linarith
  apply eq_neg_of_add_eq_zero_left
  apply norm_le_zero_iff.mp
  have h3 := norm_add_sq_real (a-p) (‖a-p‖ • D.normal p)
  rw [real_inner_smul_right,norm_smul,Real.norm_of_nonneg (norm_nonneg _),
    s.unit _ hp,mul_one] at h3
  nlinarith [mul_le_mul_of_nonneg_left hi (norm_nonneg (a-p))]

lemma near_geometry (h : Near D a p) (hy : y ∈ D.boundary) :
    ‖a-p‖ ≤ ‖y-a‖ ∧ ‖p-y‖ ≤ 2*‖y-a‖ ∧ ‖y-a‖ ≤ ‖a-p‖+‖p-y‖ := by
  have h1 := h.2.2 _ hy
  have h2 := norm_sub_le_norm_sub_add_norm_sub p a y
  have h3 := norm_sub_le_norm_sub_add_norm_sub y p a
  rw [norm_sub_rev a y] at h1 h2
  rw [norm_sub_rev p a] at h2 h3
  rw [norm_sub_rev y p] at h3
  exact ⟨h1,by linarith,by linarith⟩

lemma distance_gap (s : Rolling D.inner D.normal r) (h : Near D a p) (hy : y ∈ D.boundary)
    (hr : ‖a-p‖ < r) :
    |‖y-a‖ - ‖y-offset D ‖a-p‖ p‖| ≤ 2*(2*r)⁻¹ * ‖p-y‖^2 := by
  let t := ‖a-p‖
  let z := offset D t p
  have h₁ : y-a = (y-p)+t • D.normal p := by
    rw [show t • D.normal p = -(a-p) by rw [near_direction s h,neg_neg]]
    abel
  have h₂ : y-z = (y-p)-t • D.normal p := by unfold z offset;abel
  have he : ‖y-a‖^2 - ‖y-z‖^2 = 4*t*⟪D.normal p,y-p⟫ := by
    rw [h₁,h₂,norm_add_sq_real,norm_sub_sq_real (y-p),real_inner_smul_right,real_inner_comm]
    ring
  have hd := congrArg abs he
  have ht : 0 < t := h.pos
  rw [sq_sub_sq,abs_mul,abs_of_nonneg (add_nonneg (norm_nonneg _) (norm_nonneg _)),
    abs_mul,abs_of_pos (by positivity : 0 < 4*t)] at hd
  have hm := s.chord D.isOpen_inner (show p ∈ frontier D.inner by rw [D.frontier_inner];exact h.2.1)
    (show y ∈ frontier D.inner by rwa [D.frontier_inner])
  rw [norm_sub_rev y p] at hm
  have h1 : t ≤ ‖y-a‖ := (near_geometry h hy).1
  have h2 : t ≤ ‖y-z‖ := by rw [norm_sub_rev];exact (offset_bounds s h.2.1 hy ht hr).1
  apply le_of_mul_le_mul_right _ (show 0 < 2*t by positivity)
  refine (mul_le_mul_of_nonneg_left (show 2*t ≤ ‖y-a‖+‖y-z‖ by linarith) (abs_nonneg _)).trans ?_
  rw [mul_comm _ (‖y-a‖+‖y-z‖),hd]
  exact (mul_le_mul_of_nonneg_left hm (by positivity : 0 ≤ 4*t)).trans_eq (by ring)

def mirror (D : SmoothDomain d) (p : V) (t : ℝ) (x : V) :=
  (- (sphereArea d)⁻¹) • (cauchy (coords d) d (offset D t p) x * normalMatrix D p)

end Szego.Geometry.Pole
