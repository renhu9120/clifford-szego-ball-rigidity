import SzegoDomain.Taper

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma holder_interpolate {s t A B u : ℝ} (hs : 0 ≤ s) (ht : 0 < t)
    (ha : 0 ≤ A) (hb : 0 ≤ B) (h1 : u ≤ A*s) (h2 : u ≤ B*t^2) :
    u ≤ (A+B)*t*s^(1/2:ℝ) := by
  rw [← Real.sqrt_eq_rpow,add_mul,add_mul]
  rcases le_total (Real.sqrt s) t with h|h
  · apply h1.trans
    apply le_add_of_le_of_nonneg _ (by positivity)
    have he := mul_le_mul_of_nonneg_left h (mul_nonneg ha (Real.sqrt_nonneg s))
    nlinarith only [he,congrArg (A*·) (Real.sq_sqrt hs)]
  · apply h2.trans
    apply le_add_of_nonneg_of_le (by positivity)
    rw [sq,← mul_assoc]
    exact mul_le_mul_of_nonneg_left h (by positivity)

lemma adjusted_bound {D : SmoothDomain d} {x y : V} (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) {r : ℝ} (s : Rolling D.inner D.normal r)
    {g : V → Ops d} {L t : ℝ} (hL : 0 ≤ L) (ht : 0 < t) (ht' : t ≤ 1)
    (h1 : ‖g x‖ ≤ 2*L*t^2) (h2 : ‖g y‖ ≤ 2*L*t^2)
    (hl : ‖g x - g y‖ ≤ 3*L*‖x-y‖) :
    ‖g y - normalMatrix D y * (normalMatrix D x * g x)‖ ≤
      (3*L + r⁻¹*‖coords d‖^2*(2*L) + (1+‖coords d‖^2)*(2*L)) * t * ‖x-y‖^(1/2:ℝ) := by
  have hr := s.pos
  have hN : normalMatrix D x * normalMatrix D x = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hx,one_pow,one_smul]
  have hb := normal_size D hx
  have hc := normal_size D hy
  apply holder_interpolate (norm_nonneg _) ht (by positivity) (by positivity)
  · have he : g y - normalMatrix D y * (normalMatrix D x * g x) =
        (g y-g x) + (normalMatrix D x-normalMatrix D y)*(normalMatrix D x*g x) := by
      rw [sub_mul,← mul_assoc (normalMatrix D x) (normalMatrix D x),hN,one_mul]
      abel
    rw [he]
    refine (norm_add_le _ _).trans ?_
    have h3 := h1.trans (mul_le_of_le_one_right (by positivity) (pow_le_one₀ ht.le ht'))
    have hh := (norm_mul_le _ _).trans (mul_le_mul hb h3 (norm_nonneg _) (norm_nonneg (coords d)))
    have h4 := (norm_mul_le _ _).trans (mul_le_mul (normal_lipschitz s hx hy) hh
      (norm_nonneg _) (by positivity))
    rw [norm_sub_rev (g x) (g y)] at hl
    linarith only [hl,h4]
  · have h3 := (norm_mul_le _ _).trans (mul_le_mul hb h1 (norm_nonneg _) (norm_nonneg (coords d)))
    have h4 := (norm_mul_le _ _).trans (mul_le_mul hc h3 (norm_nonneg _) (norm_nonneg (coords d)))
    refine (norm_sub_le _ _).trans ?_
    linarith only [h2,h4]

lemma small_cost (D : SmoothDomain d) (hd : 2 < d) (L : ℝ) (hL : 0 ≤ L) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ t : ℝ, 0 < t → t ≤ 1 → ∀ g : V → Ops d,
      (∀ x ∈ D.boundary, ‖g x‖ ≤ 2*L*t^2) →
      (∀ x ∈ D.boundary, ∀ y ∈ D.boundary, ‖g x-g y‖ ≤ 3*L*‖x-y‖) →
      ∀ v : OperatorWall D, (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] g →
      Costs D (fun _ => 1) v (C*t) := by
  obtain ⟨r,s⟩ := smooth_rolling D
  have hr := s.pos
  let M := 3*L + r⁻¹*‖coords d‖^2*(2*L) + (1+‖coords d‖^2)*(2*L)
  have hM : 0 ≤ M := by unfold M;positivity
  have hdr : (2:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B,hB,hb⟩ := D.exists_integral_rpow_neg_le (by omega : 0 < d)
    (α := (d:ℝ)-1-1/2) (by linarith) (by linarith)
  refine ⟨M*B,by positivity,?_⟩
  intro t ht ht' g h1 h2 v hv x hx _
  let b := normalMatrix D x * g x
  let F := fun y => ‖y-x‖^(-((d:ℝ)-1-1/2))
  have hi : Integrable (fun y => M*t*F y) D.surfaceMeasure := (hb x).1.const_mul _
  have he : ∀ᵐ y ∂D.surfaceMeasure, ‖radialCost D v x b y‖ ≤ M*t*F y := by
    filter_upwards [hv,D.ae_mem_boundary,(smooth_surface D hd.le).nonatomic x
      (by rwa [D.frontier_inner])] with y hy hz hn
    rw [radialCost,hy,Real.norm_of_nonneg (by positivity)]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hn)
    have h := adjusted_bound hx hz s hL ht ht' (h1 _ hx) (h1 _ hz) (h2 x hx y hz)
    refine (mul_le_mul_of_nonneg_left h (by positivity : 0 ≤ 1/‖x-y‖^(d-1))).trans ?_
    change _ * (M*t*_) ≤ M*t*F y
    unfold F
    rw [norm_sub_rev y x,← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,
      one_div (‖x-y‖^((d:ℝ)-1)),← Real.rpow_neg hp.le,mul_left_comm,
      ← Real.rpow_add hp,show -((d:ℝ)-1)+1/2 = -((d:ℝ)-1-1/2) by ring]
  have hm : AEStronglyMeasurable (radialCost D v x b) D.surfaceMeasure := by
    have h : Measurable (fun y => 1/‖x-y‖^(d-1)) := by fun_prop
    exact h.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).sub
      ((normal_bounded D).aestronglyMeasurable.mul aestronglyMeasurable_const)).norm
  have hg := hi.mono' hm he
  refine ⟨b,hg,(integral_mono_ae hg hi (he.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul,mul_right_comm M B]
  exact mul_le_mul_of_nonneg_left (hb x).2 (by positivity)

end KS
end Szego.Geometry
