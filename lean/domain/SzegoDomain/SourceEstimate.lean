import SzegoDomain.LocalizedBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def radialCost (D : SmoothDomain d) (v : OperatorWall D) (x : V) (b : Ops d) (y : V) :=
  1 / ‖x-y‖^(d-1) * ‖v y - normalMatrix D y * b‖

def fieldCost (d : ℕ) := ‖coords d‖ * (2^(d-1) * ‖coords d‖)

lemma normal_size (D : SmoothDomain d) {x : V} (hx : x ∈ D.boundary) :
    ‖normalMatrix D x‖ ≤ ‖coords d‖ := by
  have h := (coords d).le_opNorm (D.normal x)
  rwa [D.norm_normal_of_mem_boundary hx,mul_one] at h

variable {D : SmoothDomain d} {r t : ℝ}

lemma off_cauchy_size (s : Rolling D.inner D.normal r) (hd : 0 < d) (ht : 0 < t) (hr : t < r)
    {x y : V} (hx : x ∈ D.boundary) (hy : y ∈ D.boundary) (hn : x ≠ y) :
    ‖cauchy (coords d) d (offset D t x) y‖ ≤
      2^(d-1)*‖coords d‖ * (1 / ‖x-y‖^(d-1)) := by
  obtain ⟨e1,e2,_⟩ := offset_bounds s hx hy ht hr
  have hp := ht.trans_le e1
  have hy' := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
  rw [cauchy,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((coords d).le_opNorm _) (by positivity)).trans ?_
  rw [norm_sub_rev y _, show ‖offset D t x-y‖^d =
    ‖offset D t x-y‖^(d-1) * ‖offset D t x-y‖ by rw [← pow_succ,Nat.sub_add_cancel hd]]
  have h := pow_le_pow_left₀ hy'.le e2 (d-1)
  rw [mul_pow] at h
  field_simp
  linarith only [mul_le_mul_of_nonneg_left h (norm_nonneg (coords d))]

lemma off_subtract (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (ht : 0 < t) (hr : t < r)
    (v : OperatorWall D) {x : V} (hx : x ∈ D.boundary) (b : Ops d) :
    integralOp D t (szegoProjection D v) x =
      -(normalMatrix D x * ∫ y, cauchy (coords d) d (offset D t x) y *
        (v y - normalMatrix D y * b) ∂D.surfaceMeasure) := by
  let z := offset D t x
  have hz := offset_outside s ht hr hx
  have hn : z ∉ D.boundary := fun h => hz (wall_closure D h)
  have hi : Integrable (fun y => cauchy (coords d) d z y * v y) D.surfaceMeasure :=
    (Para.cauchy_bdd D hn).integrable_mul (memLp_one_iff_integrable.mpr (wallLp_int D v))
  obtain ⟨hj,he⟩ := clifford_flux D (by omega) (axes_frame d) hn
  rw [ite_eq_right (show z ∉ D.inner from fun h => hz (subset_closure h)),zero_smul] at he
  rw [off_projected s hd ht hr v hx]
  unfold normalMatrix
  simp_rw [mul_sub,← mul_assoc (cauchy _ _ _ _) _ b]
  rw [integral_sub hi (hj.mul_const b),mul_int hj,he,zero_mul,sub_zero]
  rfl

lemma radial_limit_value (s : Rolling D.inner D.normal r) (hd : 2 ≤ d)
    (v : OperatorWall D) {x : V} (hx : x ∈ D.boundary) {b : Ops d}
    (hi : Integrable (radialCost D v x b) D.surfaceMeasure) :
    (Tendsto (fun t => integralOp D t (szegoProjection D v) x)
      (𝓝[>] (0:ℝ)) (𝓝 (-(normalMatrix D x * ∫ y, cauchy (coords d) d (offset D 0 x) y *
        (v y - normalMatrix D y * b) ∂D.surfaceMeasure)))) ∧
    ∀ t, 0 < t → t < r → ‖integralOp D t (szegoProjection D v) x‖ ≤
      fieldCost d * ∫ y, radialCost D v x b y ∂D.surfaceMeasure := by
  let F := fun t y => cauchy (coords d) d (offset D t x) y * (v y - normalMatrix D y * b)
  let C := 2^(d-1)*‖coords d‖
  have hm (t) : AEStronglyMeasurable (F t) D.surfaceMeasure := by
    have h : Measurable (cauchy (coords d) d (offset D t x)) := by
      let g := fun y : V => (offset D t x,y)
      change Measurable (Function.uncurry (cauchy (coords d) d) ∘ g)
      exact kernel_measurable.comp (measurable_const.prodMk measurable_id)
    exact h.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).sub
      ((normal_bounded D).aestronglyMeasurable.mul aestronglyMeasurable_const))
  have hbd (t : ℝ) (ht : 0 < t) (hr : t < r) :
      ∀ᵐ y ∂D.surfaceMeasure, ‖F t y‖ ≤ C * radialCost D v x b y := by
    filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
      (by rwa [D.frontier_inner])] with y hy hn
    unfold F radialCost
    rw [← mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right
      (off_cauchy_size s (by omega) ht hr hx hy hn) (norm_nonneg _))
  constructor
  · have hlim : Tendsto (fun t => ∫ y, F t y ∂D.surfaceMeasure) (𝓝[>] (0:ℝ))
        (𝓝 (∫ y, F 0 y ∂D.surfaceMeasure)) := by
      refine tendsto_integral_filter_of_dominated_convergence _
        (Eventually.of_forall hm) ?_ (hi.const_mul C) ?_
      · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)]
          with t ht hr
        exact hbd t ht hr
      · filter_upwards [(smooth_surface D hd).nonatomic x (by rwa [D.frontier_inner])] with y hy
        have h : Continuous (fun t => offset D t x) := by unfold offset;fun_prop
        have he : offset D 0 x ≠ y := by simpa [offset] using hy
        have hh := (cauchy_smooth (coords d) he).continuousAt.tendsto.comp
          (h.continuousAt (x := 0)).tendsto
        unfold F
        simp_rw [cauchy_swap (coords d) (offset D _ x) y]
        exact ((hh.neg.mul tendsto_const_nhds).mono_left nhdsWithin_le_nhds)
    refine ((tendsto_const_nhds (x := normalMatrix D x)).mul hlim).neg.congr' ?_
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)]
      with t ht hr
    exact (off_subtract s hd ht hr v hx b).symm
  · intro t ht hr
    have he := norm_integral_le_of_norm_le (hi.const_mul C) (hbd t ht hr)
    rw [integral_const_mul] at he
    rw [off_subtract s hd ht hr v hx b,norm_neg,fieldCost,mul_assoc]
    exact (norm_mul_le _ _).trans (mul_le_mul (normal_size D hx) he
      (norm_nonneg _) (norm_nonneg (coords d)))

lemma radial_limit (s : Rolling D.inner D.normal r) (hd : 2 ≤ d)
    (v : OperatorWall D) {x : V} (hx : x ∈ D.boundary) {b : Ops d}
    (hi : Integrable (radialCost D v x b) D.surfaceMeasure) :
    (∃ q : Ops d, Tendsto (fun t => integralOp D t (szegoProjection D v) x)
      (𝓝[>] (0:ℝ)) (𝓝 q)) ∧
    ∀ t, 0 < t → t < r → ‖integralOp D t (szegoProjection D v) x‖ ≤
      fieldCost d * ∫ y, radialCost D v x b y ∂D.surfaceMeasure := by
  have h := radial_limit_value s hd v hx hi
  exact ⟨⟨_,h.1⟩,h.2⟩

end KS
end Szego.Geometry
