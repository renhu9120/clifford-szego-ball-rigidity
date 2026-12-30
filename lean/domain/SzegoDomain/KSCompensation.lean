import SzegoDomain.KSBounds

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def compensated (D : SmoothDomain d) (ψ : V → ℝ) (t : ℝ) (x y : V) :=
  ψ x • kernelSum D t x y -
    (2 * ψ y * flux D.normal (offset D t y) x d) • (1 : Ops d)

def scalarRem (D : SmoothDomain d) (ψ : V → ℝ) (t : ℝ) (x y : V) :=
  (ψ x - ψ y) * (t*qdist D t x y) +
    ψ y * (t*(qdist D t x y - qdist D t y x) - remFlux D t y x)

lemma compensation (D : SmoothDomain d) (ψ : V → ℝ) (t : ℝ) {x : V} (hx : x ∈ D.boundary)
    (y : V) : compensated D ψ t x y = ψ x • weakPart D t x y +
      (2 * scalarRem D ψ t x y) • (1 : Ops d) := by
  rw [compensated,split D t hx,flux_split D t y hx,smul_add,smul_smul,
    add_sub_assoc]
  have he (a b : ℝ) : a • (1 : Ops d) - b • (1 : Ops d) = (a-b) • (1 : Ops d) :=
    (sub_smul a b (1 : Ops d)).symm
  rw [he]
  apply congrArg (ψ x • weakPart D t x y + ·)
  apply congrArg (fun s : ℝ => s • (1 : Ops d))
  unfold scalarRem
  ring

variable {D : SmoothDomain d} {r t : ℝ} {x y : Space d}

lemma scale_error (hd : 2 ≤ d) (ht : 0 < t) (hne : x ≠ y) :
    ‖x-y‖ * approxKernel t x y ≤ newton x y d ∧
    t * approxKernel t x y ≤ newton x y d := by
  have he := scale_bound hd ht hne
  unfold approxKernel
  have h (s : ℝ) (hs : s ≤ t+‖x-y‖) :
      s * (t/(t+‖x-y‖)^d) ≤ newton x y d := by
    apply le_trans _ he
    rw [one_div,div_eq_mul_inv,← mul_assoc,mul_comm ((t+‖x-y‖)^d)⁻¹]
    apply mul_le_mul_of_nonneg_right _ (by positivity)
    rw [sq]
    exact mul_le_mul hs (le_add_of_nonneg_right (norm_nonneg _)) ht.le (by positivity)
  exact ⟨h _ (le_add_of_nonneg_left ht.le),h _ (le_add_of_nonneg_right (norm_nonneg _))⟩

def scalarC (d : ℕ) (r L M : ℝ) :=
  L*3^d + M*((d:ℝ)*(16*(2*r)⁻¹)*3^d + 3^d*((2*r)⁻¹+r⁻¹))

lemma scalarRem_bound (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) (hne : x ≠ y)
    {ψ : Space d → ℝ} {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (he : |ψ x-ψ y| ≤ L * ‖x-y‖) (hb : |ψ y| ≤ M) :
    |scalarRem D ψ t x y| ≤ scalarC d r L M * newton x y d := by
  have hR := s.pos
  have hP := approx_nn ht x y
  have hq := shift_mass_bounds s hx hy ht hr
  obtain ⟨a,b⟩ := scale_error hd ht hne
  have h1 : |(ψ x-ψ y)*(t*qdist D t x y)| ≤ L*3^d * newton x y d := by
    rw [abs_mul,abs_of_nonneg (hP.trans hq.1)]
    refine (mul_le_mul he hq.2 (hP.trans hq.1) (by positivity)).trans ?_
    linarith only [mul_le_mul_of_nonneg_left a (by positivity : 0 ≤ L*3^d)]
  have h2 := offset_diff_le s hx hy ht hr
  have h3 := offset_diff_le s hy hx ht hr
  rw [approx_symm t y x] at h3
  let C := (d:ℝ)*(16*(2*r)⁻¹)*3^d
  have h4 : |t * (qdist D t x y - qdist D t y x)| ≤ C * newton x y d := by
    rw [abs_mul,abs_of_pos ht]
    have h5 : |qdist D t x y - qdist D t y x| ≤ C*approxKernel t x y :=
      abs_le.mpr ⟨by unfold C;linarith,h2⟩
    refine (mul_le_mul_of_nonneg_left h5 ht.le).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul_of_nonneg_left b (by unfold C;positivity)
  have h6 := tame_remFlux s hd hy hx ht hr hne.symm
  rw [Real.norm_eq_abs,show newton y x d = newton x y d by unfold newton;rw [norm_sub_rev]] at h6
  unfold scalarRem
  refine (abs_add_le _ _).trans (le_trans (add_le_add_right
    (show |ψ y * (t*(qdist D t x y-qdist D t y x)-remFlux D t y x)| ≤
      M * (C*newton x y d + (3^d*((2*r)⁻¹+r⁻¹))*newton x y d) by
      rw [abs_mul]
      exact mul_le_mul hb ((abs_sub _ _).trans (add_le_add h4 h6)) (abs_nonneg _) hm) _) ?_)
  unfold C scalarC
  linarith only [h1]


lemma comp_bound (s : Rolling D.inner D.normal r) (hd : 2 ≤ d) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) (hne : x ≠ y)
    {ψ : Space d → ℝ} {L M : ℝ} (hl : 0 ≤ L) (hm : 0 ≤ M)
    (he : |ψ x-ψ y| ≤ L * ‖x-y‖) (ha : |ψ x| ≤ M) (hb : |ψ y| ≤ M) :
    ‖compensated D ψ t x y‖ ≤
      (M*kernelBound d r + 2*scalarC d r L M * ‖(1:Ops d)‖) * newton x y d := by
  rw [compensation D ψ t hx]
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_eq_abs,abs_mul,
    abs_of_pos (by norm_num : (0:ℝ)<2)]
  have ha' := mul_le_mul ha (tame_weakPart s hd hx hy ht hr hne) (norm_nonneg _) hm
  have hb' := mul_le_mul_of_nonneg_right
    (mul_le_mul_of_nonneg_left (scalarRem_bound s hd hx hy ht hr hne hl hm he hb)
      (by norm_num : (0:ℝ) ≤ 2)) (norm_nonneg (1:Ops d))
  linarith only [ha',hb']

lemma without_diagonal (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∀ᵐ p ∂doubleWall D, p.1 ≠ p.2 := by
  have hm : MeasurableSet {p : V × V | p.1 ≠ p.2} :=
    (isOpen_ne_fun continuous_fst continuous_snd).measurableSet
  apply (Measure.ae_prod_iff_ae_ae hm).mpr
  filter_upwards [(smooth_surface D hd).support.1] with x hx
  exact (smooth_surface D hd).nonatomic x hx

lemma comp_tendsto (D : SmoothDomain d) (ψ : V → ℝ) (hne : x ≠ y) :
    Tendsto (fun t => compensated D ψ t x y) (𝓝[>] (0:ℝ)) (𝓝 (compensated D ψ 0 x y)) := by
  have hs : ‖offset D 0 x - y‖ ≠ 0 := by
    simpa [offset] using (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne))
  have hs' : ‖offset D 0 y - x‖ ≠ 0 := by
    simpa [offset] using (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hne.symm))
  have hx' (z : V) : Continuous (fun t => offset D t z) := by unfold offset;fun_prop
  have hv : ContinuousAt (fun t => shiftVector D t x y) 0 := by
    unfold shiftVector qdist
    exact (continuousAt_const.div (((hx' x).continuousAt.sub continuousAt_const).norm.pow _)
      (pow_ne_zero _ hs)).smul ((hx' x).continuousAt.sub continuousAt_const)
  have hf : ContinuousAt (fun t => flux D.normal (offset D t y) x d) 0 := by
    unfold flux
    exact (continuousAt_const.inner ((hx' y).continuousAt.sub continuousAt_const)).div
      (((hx' y).continuousAt.sub continuousAt_const).norm.pow _) (pow_ne_zero _ hs')
  have hg : Tendsto (fun t => coords d (shiftVector D t x y)) (𝓝 0)
      (𝓝 (coords d (shiftVector D 0 x y))) :=
    (coords d).continuous.continuousAt.tendsto.comp hv.tendsto
  have h1 := (hg.mul (tendsto_const_nhds (x := normalMatrix D y))).add
    ((tendsto_const_nhds (x := normalMatrix D x)).mul hg)
  have h2 := (tendsto_const_nhds (x := ψ x)).smul h1
  have h3 := ((tendsto_const_nhds (x := 2*ψ y)).mul hf.tendsto).smul
    (tendsto_const_nhds (x := (1:Ops d)))
  exact (h2.sub h3).mono_left nhdsWithin_le_nhds

end KS
end Szego.Geometry
