import SzegoDomain.ReflectedBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def rawCauchy (D : SmoothDomain d) (f : V → Ops d) (x : V) :=
  ∫ y, (cauchy (coords d) d x y * normalMatrix D y) * f y ∂D.surfaceMeasure

lemma raw_inside (D : SmoothDomain d) (hd : 0 < d) {h : traceSpace D (coords d)}
    {f : V → Ops d} (he : f =ᶠ[ae D.surfaceMeasure] h.val) (x : V) :
    rawCauchy D f x = sphereArea d • hardyField D (coords d) h x := by
  unfold rawCauchy hardyField cauchyExtension layer
  rw [← integral_smul]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy,normalWeight,smul_mul_assoc,mul_smul_comm,smul_inv_smul₀
    (sphereArea_pos hd).ne',mul_assoc]
  rfl

lemma raw_outside (D : SmoothDomain d) (hd : 0 < d) {h : traceSpace D (coords d)}
    {f : V → Ops d} (he : f =ᶠ[ae D.surfaceMeasure] h.val) {z : V} (hz : z ∉ closure D.inner) :
    rawCauchy D f z = 0 := by
  refine Eq.trans (integral_congr_ae ?_)
    (exterior_zero D hd _ (project_normal_zero D h.property) hz)
  filter_upwards [he,normal_ae D h.val] with y hy hn
  rw [hy,hn,mul_assoc]

def remainder (D : SmoothDomain d) (f : V → Ops d) (p x y : V) :=
  (cauchy (coords d) d x y * normalMatrix D y) * (f y - f p)

open scoped Classical in
lemma integrate_remainder (D : SmoothDomain d) (hd : 0 < d) {f : V → Ops d}
    (hf : ContinuousOn f D.boundary) (p : V) {x : V} (hx : x ∉ D.boundary) :
    Integrable (remainder D f p x) D.surfaceMeasure ∧
    (∫ y, remainder D f p x y ∂D.surfaceMeasure) =
      rawCauchy D f x - (if x ∈ D.inner then sphereArea d else 0) • f p := by
  have hk : ContinuousOn (cauchy (coords d) d x) D.boundary :=
    fun y hy => (cauchy_smooth (coords d) (show y ≠ x from fun e => hx (e ▸ hy))).continuousAt.continuousWithinAt
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)
  have hi : Integrable (fun y => (cauchy (coords d) d x y * normalMatrix D y) * f y)
      D.surfaceMeasure := D.integrable_of_continuousOn ((hk.mul hn).mul hf)
  obtain ⟨hj,he⟩ := clifford_flux D hd (axes_frame d) hx
  unfold remainder rawCauchy normalMatrix
  unfold normalMatrix at hi
  simp_rw [mul_sub]
  refine ⟨hi.sub (hj.mul_const (f p)),?_⟩
  rw [integral_sub hi (hj.mul_const (f p)),mul_int hj,he,smul_mul_assoc,one_mul]

variable {D : SmoothDomain d} {r t α β L : ℝ} {p x y : Space d}

lemma comparison_point (s : Rolling D.inner D.normal r) (ht : 0 < t) (hr : t < r)
    (hp : p ∈ D.boundary) (hy : y ∈ D.boundary)
    (hx : ‖x-p‖ = t) (hmin : t ≤ ‖y-x‖)
    (ha : 0 < α) (hb : β < 1) {f : V → Ops d}
    (hL : 0 ≤ L) (hl : ‖f y-f p‖ ≤ L*‖y-p‖^α) :
    ‖remainder D f p x y - remainder D f p (offset D t p) y‖ ≤
    (reflectionBound d α * L * t^β) * ‖y-x‖^(-((d:ℝ)-1-α+β)) := by
  let z := offset D t p
  have hz : ‖z-p‖ = t := by
    unfold z offset
    rw [add_sub_cancel_left,norm_smul,Real.norm_of_nonneg ht.le,D.norm_normal_of_mem_boundary hp,mul_one]
  have h1 : ‖x-z‖ ≤ 2*t := by
    have h := norm_sub_le_norm_sub_add_norm_sub x p z
    rw [hx,norm_sub_rev p z,hz] at h
    linarith
  have h2 : t ≤ ‖y-z‖ := by
    rw [norm_sub_rev]
    exact (offset_bounds s hp hy ht hr).1
  have h3 : ‖y-x‖ / 3 ≤ ‖y-z‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub y z x
    rw [norm_sub_rev z x] at h
    linarith
  have h4 : ‖y-p‖ ≤ 2*‖y-x‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub y x p
    linarith
  have hn : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have h := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at h
  have hy' := ht.trans_le hmin
  have he := fundamental_bound h1 (by positivity : 0 < ‖y-x‖/3) (by linarith) h3
  have hf := hl.trans (mul_le_mul_of_nonneg_left (Real.rpow_le_rpow (norm_nonneg _) h4 ha.le) hL)
  unfold remainder
  rw [← sub_mul,← sub_mul]
  refine (norm_mul_le _ _).trans ((mul_le_mul ((norm_mul_le _ _).trans
    (mul_le_mul he hn (norm_nonneg _) (by positivity))) hf (norm_nonneg _) (by positivity)).trans ?_)
  rw [div_pow,one_div_div,Real.mul_rpow (by norm_num) (norm_nonneg _)]
  have hd := distance_power (α := α) ht hmin hb d
  have h' := mul_le_mul_of_nonneg_left hd
    (by unfold reflectionBound;positivity : 0 ≤ reflectionBound d α * L)
  unfold reflectionBound at *
  simp only [div_eq_mul_inv] at h' ⊢
  linarith only [h']

end KS
end Szego.Geometry
