import SzegoDomain.MirrorBound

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

lemma mirror_field (D : SmoothDomain d) (hd : 0 < d) {p : V} {t : ℝ}
    (hz : offset D t p ∉ closure D.inner) :
    ∃ b : traceSpace D (coords d), (b.val : V → Ops d) =ᶠ[ae D.surfaceMeasure] mirror D p t ∧
      EqOn (hardyField D (coords d) b) (mirror D p t) D.inner := by
  let z := offset D t p
  let q := (- (sphereArea d)⁻¹) • normalMatrix D p
  have he (y) : mirror D p t y = cauchy (coords d) d z y * q := by
    unfold q z mirror; rw [mul_smul_comm]
  have hh (x) (hx : x ∈ closure D.inner) : x ≠ z := fun e => hz (show z ∈ closure D.inner from e ▸ hx)
  have hs (x) (hx : x ∈ closure D.inner) : ContDiffAt ℝ 1 (mirror D p t) x := by
    rw [funext he]
    exact ((cauchy_smooth _ (hh x hx)).of_le (by simp)).mul contDiffAt_const
  have hl (x) (hx : x ∈ D.inner) :
      leftD (axes d) (coords d ∘ axes d) (mirror D p t) x = 0 := by
    have h := hh x (subset_closure hx)
    have hp (v : V) : pd v (mirror D p t) x = pd v (cauchy (coords d) d z) x * q := by
      rw [funext he]
      let L := (ContinuousLinearMap.mul ℝ (Ops d)).flip q
      exact DFunLike.congr_fun (L.hasFDerivAt.comp x (cauchy_deriv hd h (coords d)).1.hasFDerivAt).fderiv v
    simp only [leftD,hp,← mul_assoc,← Finset.sum_mul]
    exact (congrArg (· * q) (cauchy_left (axes_frame d) hd h)).trans (zero_mul _)
  have hm := wall_l2 D (f := mirror D p t) (fun _ hy =>
    (hs _ (wall_closure _ hy)).continuousAt.continuousWithinAt)
  have hreg : hm.toLp _ ∈ regularTraces D (coords d) := ⟨_,hs,hl,hm.coeFn_toLp⟩
  exact ⟨⟨_,(Submodule.span ℝ _).le_topologicalClosure (Submodule.subset_span hreg)⟩,
    hm.coeFn_toLp,extend_trace_field D hd (axes_frame d) hs hl hm.coeFn_toLp⟩

lemma scaled_error {b u M t : ℝ} (hd : 2 ≤ d) (ht : 0 < t)
    (hu : 0 < u) (hb : 0 ≤ b) (he : b ≤ M*(1/(t+u)^(d-2))) :
    t^(d-1) * b^2 ≤ (M^2*t)*(1/u^(d-2)) := by
  have hh := mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hb he 2)
    (by positivity : 0 ≤ t^(d-1))
  rw [show t^(d-1) = t^(d-2)*t by rw [← pow_succ,show d-2+1 = d-1 by omega]] at hh ⊢
  refine hh.trans ?_
  have h1 := pow_le_pow_left₀ ht.le (show t ≤ t+u by linarith) (d-2)
  have h2 := pow_le_pow_left₀ hu.le (show u ≤ t+u by linarith) (d-2)
  rw [mul_pow,one_div,inv_pow,← div_eq_mul_inv,← mul_div_assoc,mul_one_div,
    div_le_div_iff₀ (by positivity) (by positivity)]
  have h3 := mul_le_mul_of_nonneg_left (mul_le_mul h1 h2 (by positivity) (by positivity))
    (by positivity : 0 ≤ M^2*t)
  convert h3 using 1 <;> ring

theorem mirror_energy (D : SmoothDomain d) (hd : 2 ≤ d) (s : Rolling D.inner D.normal r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (a : V) (ha : a ∈ D.inner) (p : V), Near D a p → ‖a-p‖ < r →
      ∃ h : traceSpace D (coords d), ‖a-p‖^(d-1)*‖h.val‖^2 ≤ C*‖a-p‖ ∧
        EqOn (hardyField D (coords d) h)
          (fun y => szegoKernel D ha y - mirror D p ‖a-p‖ y) D.inner := by
  obtain ⟨B,hB⟩ := newton_bound D hd
  let M := mirrorFactor d r / sphereArea d
  let T := szegoProjection D
  refine ⟨‖T‖^2*(M^2* |B|),by positivity,?_⟩
  intro a ha p hx hr
  obtain ⟨b,hb,he⟩ := mirror_field D (by omega) (offset_outside s hx.pos hr hx.2.1)
  let u := datumLp D ha - b.val
  have hi : ‖a-p‖^(d-1) * ‖u‖^2 ≤ (M^2*‖a-p‖)* |B| := by
    rw [← NT.wall_energy D,← integral_const_mul]
    have hp : p ∈ frontier D.inner := by rw [D.frontier_inner];exact hx.2.1
    have hm := (smooth_surface D hd).weak_singular p hp
    refine (integral_mono_ae ((Lp.memLp u).norm.integrable_sq.const_mul _)
      (hm.const_mul (M^2*‖a-p‖)) ?_).trans ?_
    · filter_upwards [D.ae_mem_boundary,(smooth_surface D hd).nonatomic p hp,
        Lp.coeFn_sub (datumLp D ha) b.val,(datum_l2 D ha).coeFn_toLp,hb] with y hy hn hs hg hu
      change _ * ‖(datumLp D ha-b.val : OperatorWall D) y‖^2 ≤ _
      rw [hs,Pi.sub_apply,show datumLp D ha y = cauchyDatum D a y from hg,hu]
      exact scaled_error hd hx.pos (norm_pos_iff.mpr (sub_ne_zero.mpr hn))
        (norm_nonneg _) (mirror_bound hd s hx hr hy)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left ((hB _ hx.2.1).trans (le_abs_self _)) (by positivity)
  refine ⟨szegoTrace D ha - b,?_,fun y hy => ?_⟩
  · have ht : (szegoTrace D ha - b).val = T u := by
      unfold T u
      rw [map_sub,szego_fixed D b.property]
      rfl
    rw [ht]
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) (T.le_opNorm u) 2)
      (by positivity : 0 ≤ ‖a-p‖^(d-1))).trans ?_
    rw [mul_pow,mul_left_comm]
    exact (mul_le_mul_of_nonneg_left hi (sq_nonneg _)).trans_eq (by ring)
  · rw [NT.field_sub D _ _ hy,he hy]
    rfl

end Szego.Geometry.Pole
