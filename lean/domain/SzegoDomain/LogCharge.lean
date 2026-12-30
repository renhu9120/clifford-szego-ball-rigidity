import SzegoDomain.ClosedGreen

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def logPlus (t : ℝ) (f : V → ℝ) (x : V) := Real.log (t + f x)
def gradSquare (f : V → ℝ) (x : V) := crossTerm (fderiv ℝ f) (fderiv ℝ f) x

lemma gradSquare_nn (f : V → ℝ) (x : V) : 0 ≤ gradSquare f x :=
  by unfold gradSquare crossTerm;exact Finset.sum_nonneg fun _ _ => mul_self_nonneg _

lemma log_lap (hf : ContDiffAt ℝ 2 f x) (ht : t+f x ≠ 0) :
    lap (axes 2) (logPlus t f) x = ((t+f x)*lap (axes 2) f x - gradSquare f x)/(t+f x)^2 := by
  have hc : ContDiffAt ℝ 2 (fun y => t+f y) x := contDiffAt_const.add hf
  have hh : ContDiffAt ℝ 2 (logPlus t f) x := hc.log ht
  have hv := ((hf.differentiableAt (by norm_num)).hasFDerivAt.const_add t)
  have hi := (hasDerivAt_inv ht).comp_hasFDerivAt x hv
  have he : fderiv ℝ (logPlus t f) =ᶠ[𝓝 x] fun y => (t+f y)⁻¹ • fderiv ℝ f y := by
    filter_upwards [hf.eventually (by simp),hc.continuousAt.eventually_ne ht] with y hy hz
    exact (((hy.differentiableAt (by norm_num)).hasFDerivAt.const_add t).log hz).fderiv
  have hd := (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).differentiableAt one_ne_zero
  have hx' := div_scaled hi.differentiableAt hd
  rw [lap_div hf] at hx'
  have hw : crossTerm (fderiv ℝ ((fun t : ℝ => t⁻¹) ∘ (fun y => t+f y))) (fderiv ℝ f) x =
      (-((t+f x)^2)⁻¹) * gradSquare f x := by
    unfold gradSquare crossTerm
    rw [hi.fderiv,Finset.mul_sum]
    simp only [smul_apply,smul_eq_mul,mul_assoc]
  rw [hw] at hx'
  rw [← lap_div hh,ballDiv,he.fderiv_eq]
  refine Eq.trans hx' ?_
  simp only [Function.comp_apply]
  field_simp
  <;> ring

lemma log_out (hf : Regular D f) (hx : x ∈ closure D.inner) (ht : t+f x ≠ 0) :
    outward D (logPlus t f) x = (t+f x)⁻¹ * outward D f x := by
  have h := (hf.differentiableOn (by norm_num) x hx).hasFDerivWithinAt
  unfold outward diff logPlus
  rw [((h.const_add t).log ht).fderivWithin (unique_closure D x hx),smul_apply,smul_eq_mul]

structure Profile (D : SmoothDomain 2) (f k : V → ℝ) : Prop where
  smooth : Regular D f
  nonneg : ∀ x ∈ closure D.inner, 0 ≤ f x
  pos : ∀ᵐ x ∂volume.restrict D.inner, 0 < f x
  harmonic : ∀ x ∈ D.inner, 0 < f x → solvesLaplace (Real.log ∘ f) x
  continuous : ContinuousOn k D.boundary
  slope : ∀ x ∈ D.boundary, outward D f x = k x * f x

namespace Profile

lemma reg (h : Profile D f k) (ht : 0 < t) : Regular D (logPlus t f) :=
  fun y hy => ((contDiffWithinAt_const (c := t)).add (h.smooth _ hy)).log
    (add_pos_of_pos_of_nonneg ht (h.nonneg y hy)).ne'

lemma charge_nn (h : Profile D f k) (ht : 0 < t) :
    0 ≤ᵐ[volume.restrict D.inner] Δ D (logPlus t f) := by
  filter_upwards [h.pos,ae_restrict_mem D.isOpen_inner.measurableSet] with y hy hi
  have hs := h.smooth.contDiffAt (closed_nhds hi)
  have h0 := log_lap (t := 0) hs (by simpa using hy.ne')
  rw [show logPlus 0 f = Real.log ∘ f by funext z;simp [logPlus],
    (h.harmonic y hi hy).2,zero_add] at h0
  have he : f y * lap (axes 2) f y - gradSquare f y = 0 :=
    (div_eq_zero_iff.mp h0.symm).resolve_right (by positivity)
  have hn : 0 ≤ lap (axes 2) f y :=
    nonneg_of_mul_nonneg_right (by linarith [gradSquare_nn f y] : 0 ≤ f y * lap (axes 2) f y) hy
  change 0 ≤ Δ D (logPlus t f) y
  rw [lap_inner (h.reg ht) hi,log_lap hs (by positivity)]
  exact div_nonneg (by nlinarith) (sq_nonneg _)

lemma flux (h : Profile D f k) (ht : 0 < t) (hy : y ∈ D.boundary) :
    outward D (logPlus t f) y = k y * (f y / (t+f y)) := by
  have hp := h.nonneg y (wall_closure D hy)
  rw [log_out h.smooth (wall_closure D hy) (by positivity),h.slope y hy,div_eq_mul_inv]
  ring

end Profile

end Szego.Geometry.Counting
