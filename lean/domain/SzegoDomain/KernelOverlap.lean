import SzegoDomain.KernelEnergy

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

lemma approx_compare {t : ℝ} {x y z : V} (ht : 0 < t) (h : ‖x-y‖ ≤ 2*‖x-z‖) :
    approxKernel t x z ≤ 2^d * approxKernel t x y := by
  unfold approxKernel
  rw [← mul_div_assoc,div_le_div_iff₀ (by positivity) (by positivity),mul_comm ((2:ℝ)^d) t,mul_assoc t]
  have hp := pow_le_pow_left₀ (by positivity : 0 ≤ t+‖x-y‖)
    (by linarith : t+‖x-y‖ ≤ 2*(t+‖x-z‖)) d
  rw [mul_pow] at hp
  exact mul_le_mul_of_nonneg_left hp ht.le

lemma row_overlap {s t : ℝ} (hs : 0 < s) (ht : 0 < t) (x y z : V) :
    approxKernel s x z * approxKernel t y z ≤
      (2^d * approxKernel s x y) * approxKernel t y z +
      (2^d * approxKernel t y x) * approxKernel s x z := by
  have hi := norm_sub_le_norm_sub_add_norm_sub x z y
  rw [norm_sub_rev z y] at hi
  have hp := approx_nn hs x z
  have hq := approx_nn ht y z
  have hr := approx_nn hs x y
  have hk := approx_nn ht y x
  by_cases h : ‖x-y‖ ≤ 2*‖x-z‖
  · exact le_add_of_le_of_nonneg (mul_le_mul_of_nonneg_right (approx_compare hs h) hq)
      (by positivity)
  · rw [mul_comm (approxKernel s x z)]
    exact le_add_of_nonneg_of_le (by positivity) (mul_le_mul_of_nonneg_right
      (approx_compare ht (by rw [norm_sub_rev y x];linarith)) hp)

def PoissonRows (K : PositiveKernel V) :=
  ∀ x, ∃ t : ℝ, 0 < t ∧ K.val x = approxKernel t x

theorem poisson_overlap (D : SmoothDomain d) (hd : 0 < d) :
    ∃ C : ℝ, 0 < C ∧ ∀ K : PositiveKernel V, PoissonRows K →
      PositiveKernel.Overlap D.surfaceMeasure K C := by
  obtain ⟨B,hB,hb⟩ := mass_upper D hd
  refine ⟨2^d*B,by positivity,?_⟩
  intro K hk x y
  obtain ⟨s,hs,hx⟩ := hk x
  obtain ⟨t,ht,hy⟩ := hk y
  have hi : Integrable (fun z => K.val x z * K.val y z) D.surfaceMeasure :=
    (K.row_mem _ x).integrable_mul (K.row_mem _ y)
  rw [hx,hy] at hi ⊢
  have h1 := (mass_integrable D ht y).const_mul (2^d * approxKernel s x y)
  have h2 := (mass_integrable D hs x).const_mul (2^d * approxKernel t y x)
  refine (integral_mono hi (h1.add h2) (row_overlap hs ht x y)).trans ?_
  simp only [Pi.add_apply]
  rw [integral_add h1 h2,integral_const_mul,integral_const_mul]
  have hp := approx_nn hs x y
  have hq := approx_nn ht y x
  refine (add_le_add (mul_le_mul_of_nonneg_left (hb t ht y) (by positivity))
    (mul_le_mul_of_nonneg_left (hb s hs x) (by positivity))).trans_eq ?_
  ring

def poissonKernel (d : ℕ) (t : ℝ) (ht : 0 < t) : PositiveKernel (Space d) :=
  ⟨approxKernel t,(approx_cont ht).measurable,approx_nn ht,
    ⟨t/t^d,by positivity,approx_bound ht⟩⟩

end Szego.Geometry.NT
