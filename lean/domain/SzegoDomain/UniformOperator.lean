import SzegoDomain.NearSphere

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

lemma sizeK_nonneg (d : ℕ) : 0 ≤ sizeK d := by unfold sizeK; positivity

theorem Round.operator_bound (h : Round D e) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    {f : V → Ops d} {B : ℝ} (hf : ∀ y ∈ D.boundary, ‖f y‖ ≤ B) :
    ‖integralOp D 0 f x‖ ≤ sphereArea d * (2*sizeK d*e*B) := by
  obtain ⟨hi,he⟩ := (smooth_surface D hd).half x (by rwa [D.frontier_inner])
  have hh := (hi.neg.const_mul (4*sizeK d*e*B))
  refine le_trans (norm_integral_le_of_norm_le hh ?_) ?_
  · filter_upwards [D.ae_mem_boundary] with y hy
    have ht := h.flux_bound hx hy
    change ‖kernelSum D 0 x y * f y‖ ≤ (4*sizeK d*e*B)*(-flux D.normal x y d)
    rw [mul_right_comm _ B]
    exact (norm_mul_le _ _).trans (mul_le_mul ht (hf y hy) (norm_nonneg _) ((norm_nonneg _).trans ht))
  · simp only [Pi.neg_apply,integral_const_mul,integral_neg,he]
    exact le_of_eq (by ring)

theorem source_bound (d : ℕ) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ (D : SmoothDomain d) (e : ℝ), Round D e →
      ∀ x ∈ D.boundary, ‖sphereArea d • cauchyDatum D 0 x - (1:Ops d)‖ ≤ C*e := by
  let S := closedBall (0:Space d) 2 \ ball 0 (1/2)
  let E := cauchy (coords d) d 0
  have hs : IsCompact S := (isCompact_closedBall _ _).diff isOpen_ball
  have he : LocallyLipschitzOn S E := by
    intro y hy
    have hn : y ≠ 0 := fun h => hy.2 (h ▸ mem_ball_self (by norm_num))
    obtain ⟨K,s,hs,hk⟩ := ((cauchy_smooth (coords d) hn).of_le (by simp : (1:ℕ∞ω) ≤ ∞)).exists_lipschitzOnWith
    exact ⟨K,s,mem_nhdsWithin_of_mem_nhds hs,hk⟩
  obtain ⟨K,hK⟩ := he.exists_lipschitzOnWith_of_compact hs
  refine ⟨‖coords d‖*K + 1,by positivity,fun D e h x hx => ?_⟩
  have hx' : x ∈ S := by
    obtain ⟨h1,h2⟩ := abs_le.mp (h.radius hx)
    simp only [S,Set.mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,not_lt]
    constructor <;> linarith [h.small]
  have hn := D.norm_normal_of_mem_boundary hx
  have hn' : D.normal x ∈ S := by
    simp only [S,Set.mem_sdiff,mem_closedBall_zero_iff,mem_ball_zero_iff,hn,not_lt]
    norm_num
  have hz : coords d (D.normal x) * E (D.normal x) = 1 := by
    unfold E
    rw [cauchy,sub_zero,hn,one_pow,inv_one,one_smul,
      cliff_sq (axes_frame d),hn,one_pow,one_smul]
  have hg : ‖E x - E (D.normal x)‖ ≤ (K:ℝ) * e := by
    have hh := hK.dist_le_mul _ hx' _ hn'
    rw [dist_eq_norm,dist_eq_norm,norm_sub_rev x] at hh
    exact hh.trans (mul_le_mul_of_nonneg_left (h.close _ hx) (by positivity))
  have hu : ‖coords d (D.normal x)‖ ≤ ‖coords d‖ := by
    simpa only [hn,mul_one] using (coords d).le_opNorm (D.normal x)
  rw [cauchyDatum,normalWeight,smul_mul_assoc,smul_inv_smul₀ (sphereArea_pos hd).ne',
    ← hz,← mul_sub]
  refine ((norm_mul_le _ _).trans (mul_le_mul hu hg (norm_nonneg _) (norm_nonneg (coords d)))).trans ?_
  rw [← mul_assoc]
  exact mul_le_mul_of_nonneg_right (lt_add_one _).le h.nonneg


end Szego.Geometry.Perturb
