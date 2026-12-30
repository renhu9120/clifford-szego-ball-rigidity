import SzegoDomain.SkewCancellation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

def leftKernel (D : SmoothDomain d) (p y : V) :=
  cauchy (coords d) d p y * normalMatrix D y

lemma left_split (D : SmoothDomain d) (p y : V) :
    leftKernel D p y = skewKernel D p y - flux D.normal p y d • (1:Ops d) := by
  rw [leftKernel,cauchy,normalMatrix,skewKernel,wedge_value,smul_sub,smul_smul,flux,
    norm_sub_rev p y,← neg_sub y p,inner_neg_right,real_inner_comm (y-p),div_eq_inv_mul,
    mul_neg,neg_smul ((‖y-p‖^d)⁻¹ * ⟪y-p,D.normal y⟫) (1:Ops d),sub_neg_eq_add,sub_add_cancel,smul_mul_assoc]

lemma truncate_limit {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]
    {f : V → E} (hf : Integrable f D.surfaceMeasure) (hd : 2 ≤ d) (hp : p ∈ D.boundary) :
    Tendsto (fun r => ∫ y in away p r, f y ∂D.surfaceMeasure) (𝓝[>] 0)
      (𝓝 (∫ y, f y ∂D.surfaceMeasure)) := by
  have he := tendsto_integral_filter_of_dominated_convergence _
    (F := fun r => (away p r).indicator f) (f := f) (l := 𝓝[>] (0:ℝ))
    (Eventually.of_forall fun r => (hf.indicator (away_meas p r)).aestronglyMeasurable)
    (Eventually.of_forall fun _ => Eventually.of_forall fun _ => norm_indicator_le_norm_self _ _)
    hf.norm (by
      filter_upwards [(smooth_surface D hd).nonatomic p (by rwa [D.frontier_inner])] with y hy
      have hh := norm_pos_iff.mpr (sub_ne_zero.mpr hy.symm)
      exact tendsto_const_nhds.congr' (eventually_of_mem
        (mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hh)) fun r hr =>
          (indicator_of_mem (show y ∈ away p r from hr) f).symm))
  exact he.congr' (Eventually.of_forall fun r => integral_indicator (away_meas _ _))

lemma constant_value (hd : 2 ≤ d) (hp : p ∈ D.boundary) (hr : 0 < r) (b : Ops d) :
    (∫ y in away p r, leftKernel D p y * b ∂D.surfaceMeasure) =
      -((∫ y in away p r, flux D.normal p y d ∂D.surfaceMeasure) • b) := by
  obtain ⟨hi,_⟩ := (smooth_surface D hd).half _ (by rwa [D.frontier_inner] : p ∈ frontier D.inner)
  have hs : IntegrableOn (skewKernel D p) (away p r) D.surfaceMeasure :=
    (integrable_indicator_iff (away_meas _ _)).mp (truncated_integrable D p hr (skew_cont D p))
  have hm : IntegrableOn (fun y => flux D.normal p y d • b) (away p r) D.surfaceMeasure :=
    (hi.smul_const b).integrableOn
  simp_rw [left_split,sub_mul,smul_mul_assoc,one_mul]
  rw [integral_sub (hs.integrable.mul_const b) hm,mul_int hs.integrable,skew_cancel D p hr,
    zero_mul,zero_sub,integral_smul_const]

theorem constant_pv (hd : 2 ≤ d) (hp : p ∈ D.boundary) (b : Ops d) :
    Tendsto (fun r => ∫ y in away p r, leftKernel D p y * b ∂D.surfaceMeasure)
      (𝓝[>] 0) (𝓝 ((sphereArea d / 2) • b)) := by
  obtain ⟨hi,he⟩ := (smooth_surface D hd).half _ (by rwa [D.frontier_inner] : p ∈ frontier D.inner)
  have hh := ((truncate_limit hi hd hp).smul (tendsto_const_nhds (x := b))).neg
  rw [he,neg_div,neg_smul (sphereArea d/2) b,neg_neg] at hh
  exact hh.congr' (eventually_of_mem self_mem_nhdsWithin fun _ hr =>
    (constant_value hd hp hr b).symm)


end Szego.Geometry.Jump
