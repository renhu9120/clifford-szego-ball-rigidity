import SzegoDomain.LiteralInverse

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d} {r t : ℝ}

lemma off_projected (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (ht : 0 < t) (hr : t < r)
    (v : OperatorWall D) {x : V} (hx : x ∈ D.boundary) :
    integralOp D t (szegoProjection D v) x =
      -(normalMatrix D x * layer D (coords d) v (offset D t x)) := by
  let z := offset D t x
  let k := szegoProjection D v
  let K := cauchy (coords d) d z
  have hz : z ∉ closure D.inner := offset_outside s ht hr hx
  have hp : 0 < d := by omega
  have hf := Para.cauchy_bdd D (show z ∉ D.boundary from fun h => hz (wall_closure D h))
  have hint (u : OperatorWall D) : Integrable (fun y => K y * u y) D.surfaceMeasure :=
    hf.integrable_mul (memLp_one_iff_integrable.mpr ((Lp.memLp _).integrable (by norm_num)))
  have hi := hint k
  have hzero := exterior_zero D hp (v-k)
    (by rw [map_sub,szego_fixed D (szego_mem D v)];exact sub_self _) hz
  have he : (∫ y, K y * k y ∂D.surfaceMeasure) = layer D (coords d) v z := by
    have heq : (fun y => K y * (v-k : OperatorWall D) y) =ᶠ[ae D.surfaceMeasure]
        fun y => K y * v y - K y * k y := by
      filter_upwards [Lp.coeFn_sub v k] with y hy
      rw [hy,Pi.sub_apply,mul_sub]
    have h := (integral_congr_ae heq.symm).trans hzero
    rw [integral_sub (hint v) hi] at h
    exact (sub_eq_zero.mp h).symm
  have hnul : szegoProjection D (normalAction D k) = 0 :=
    project_normal_zero D (szego_mem D v)
  have h0 := exterior_zero D hp _ hnul hz
  have hk := Para.cauchy_bdd D (show z ∉ D.boundary from fun h => hz (wall_closure D h))
  have hj : Integrable (fun y => K y * normalAction D k y) D.surfaceMeasure :=
    hk.integrable_mul (memLp_one_iff_integrable.mpr ((Lp.memLp _).integrable (by norm_num)))
  have eq : (fun y => kernelSum D t x y * k y) =ᶠ[ae D.surfaceMeasure]
      fun y => -(K y * normalAction D k y + normalMatrix D x * (K y * k y)) := by
    filter_upwards [normal_ae D k] with y hy
    have hneg (u v : Ops d) : -u * v = -(u*v) := by ext g i; rfl
    have hneg' (u v : Ops d) : u * -v = -(u*v) := by ext g i;simp
    rw [hy,kernelSum,shift_cauchy,hneg,hneg',add_mul,hneg,hneg,mul_assoc,mul_assoc,neg_add]
  unfold integralOp
  rw [integral_congr_ae eq,integral_neg,integral_add hj (hi.const_mul _),
    int_mul hi,he,show (∫ y, K y * normalAction D k y ∂D.surfaceMeasure) = 0 from h0,zero_add]

lemma op_meas (D : SmoothDomain d) (k : OperatorWall D) (t : ℝ) :
    AEStronglyMeasurable (integralOp D t k) D.surfaceMeasure := by
  have hi := (Lp.memLp k).integrable (by norm_num)
  have hm : AEStronglyMeasurable (productKernel D t k) (doubleWall D) :=
    (measurableSum D t).aestronglyMeasurable.mul (hi.comp_snd D.surfaceMeasure).aestronglyMeasurable
  exact hm.integral_prod_right'

theorem localized_eq (D : SmoothDomain d) (hd : 2 ≤ d) (k : OperatorWall D)
    {θ : V → ℝ} (hθ : ContDiff ℝ ∞ θ) (q : V → Ops d) {A : ℝ}
    (hb : ∀ᶠ t in 𝓝[>] (0 : ℝ), ∀ x ∈ D.boundary, ‖θ x • integralOp D t k x‖ ≤ A)
    (hl : ∀ x ∈ D.boundary, Tendsto (fun t => θ x • integralOp D t k x)
      (𝓝[>] (0:ℝ)) (𝓝 (q x))) :
    ∀ᵐ x ∂D.surfaceMeasure, θ x • (integralOp D 0 k x + sphereArea d • k x) = q x := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hi := (Lp.memLp k).integrable (by norm_num)
  have hw : Integrable (integralOp D 0 k) D.surfaceMeasure :=
    (product_int s hd le_rfl s.pos hi).integral_prod_left
  let g := fun t x => θ x • integralOp D t k x
  have hm (t) : AEStronglyMeasurable (g t) D.surfaceMeasure :=
    hθ.continuous.aestronglyMeasurable.smul (op_meas D k t)
  have hq : Integrable q D.surfaceMeasure :=
    (integrable_const A).mono' (aestronglyMeasurable_of_tendsto_ae (𝓝[>] (0:ℝ)) hm
      (D.ae_mem_boundary.mono hl)) (D.ae_mem_boundary.mono fun y hy =>
        le_of_tendsto (hl y hy).norm (hb.mono fun t h => h y hy))
  have hh := weak_to_strong D (Para.scalar_times hθ.continuous.continuousOn hi)
    (Para.scalar_times hθ.continuous.continuousOn hw) hq
  simp only [smul_add,smul_comm (θ _) (sphereArea d)]
  apply hh
  intro ψ hψ
  let u := fun y => ψ y * θ y
  have hu : ContDiff ℝ ∞ u := hψ.mul hθ
  have hlim : Tendsto (fun t => ∫ x, ψ x • g t x ∂D.surfaceMeasure)
      (𝓝[>] (0:ℝ)) (𝓝 (∫ x, ψ x • q x ∂D.surfaceMeasure)) := by
    obtain ⟨_,M,_,hM,he,_⟩ := smooth_bounds D hψ
    refine tendsto_integral_filter_of_dominated_convergence (fun _ => M*A)
      (Eventually.of_forall fun t => hψ.continuous.aestronglyMeasurable.smul (hm t))
      ?_ (integrable_const _) (D.ae_mem_boundary.mono fun x hx =>
        (tendsto_const_nhds (x := ψ x)).smul (hl x hx))
    filter_upwards [hb] with t ht
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [norm_smul]
    exact mul_le_mul (he y hy) (ht y hy) (norm_nonneg _) hM
  have w := smooth_surface D hd
  have h0 (y : V) (hy : y ∈ D.boundary) :
      (∫ x, flux D.normal (offset D 0 y) x d ∂D.surfaceMeasure) = -(sphereArea d)/2 := by
    rw [offset,zero_smul,add_zero]
    exact (w.half _ (by rwa [D.frontier_inner])).2
  have ht := test_formula s hd le_rfl s.pos hi hu h0
  have h1 : (∫ p, tested D u k 0 p ∂doubleWall D) =
      (∫ x, ψ x • q x ∂D.surfaceMeasure) := by
    apply tendsto_nhds_unique (limit_tested D hd hu hi)
    apply hlim.congr'
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds s.pos)]
      with t hp ht
    have hz (y) (hy : y ∈ D.boundary) := (w.outside _ (offset_outside s
      (show 0 < t from hp) (show t < r from ht) hy)).2
    rw [test_formula s hd (show 0 < t from hp).le (show t < r from ht) hi hu hz]
    simp only [u,g,smul_smul,mul_zero,zero_smul,integral_zero,sub_zero]
  rw [← h1,ht]
  have e (y : V) : (2 * ψ y * (-(sphereArea d)/2)) * θ y =
      2 * u y * (-(sphereArea d)/2) := by unfold u;ring
  simp only [smul_smul,e,u]

end KS
end Szego.Geometry
