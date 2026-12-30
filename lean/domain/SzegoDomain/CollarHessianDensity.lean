import SzegoDomain.CollarHessianAsymptotic

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

def densityCost (d : ℕ) (A M : ℝ) := (A * ((sphereArea d)⁻¹ * ‖coords d‖))^2 * 3^d * M

lemma density_power {k : ℕ} (hd : 2 ≤ d) (h : Near D a p)
    {M A : ℝ} (hA : 0 ≤ A)
    (hm : (∫ y, approxKernel ‖a-p‖ p y ∂D.surfaceMeasure) ≤ M)
    {K : V → Ops d} (hc : ContinuousOn K D.boundary)
    (hk : ∀ y ∈ D.boundary, ‖K y‖ ≤ A/‖y-a‖^(d-1+k)) :
    ‖a-p‖^(d-1+2*k) * (∫ y, ‖K y * normalWeight D (coords d) y‖^2 ∂D.surfaceMeasure)
      ≤ densityCost d A M := by
  have hσ := sphereArea_pos (by omega : 0 < d)
  let L := (sphereArea d)⁻¹ * ‖coords d‖
  have hL : 0 ≤ L := by unfold L;positivity
  have ht := h.pos
  have hi := ((wall_l2 D (hc.mul (weight_cont D (coords d)))).norm.integrable_sq).const_mul
    (‖a-p‖^(d-1+2*k))
  have hv := (mass_integrable D ht p).const_mul ((A*L)^2 * 3^d)
  rw [← integral_const_mul]
  refine (integral_mono_ae hi hv ?_).trans ?_
  · filter_upwards [D.ae_mem_boundary] with y hy
    have hn : ‖normalWeight D (coords d) y‖ ≤ L := by
      rw [normalWeight,norm_smul,Real.norm_of_nonneg (by positivity)]
      exact mul_le_mul_of_nonneg_left (((coords d).le_opNorm _).trans_eq
        (by rw [D.norm_normal_of_mem_boundary hy,mul_one])) (by positivity)
    have hb := (norm_mul_le (K y) (normalWeight D (coords d) y)).trans
      (mul_le_mul (hk y hy) hn (norm_nonneg _) (by positivity))
    have he := ratio_square hd (j := d-1+k) (by omega) h hy
    refine (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ (norm_nonneg _) hb 2)
      (by positivity : 0 ≤ ‖a-p‖^(d-1+2*k))).trans ?_
    apply le_of_mul_le_mul_left _ (pow_pos ht (d-1))
    calc
      _ = (A*L)^2 * ((‖a-p‖/‖y-a‖)^(d-1+k))^2 := by
        rw [← mul_assoc,← pow_add,show d-1+(d-1+2*k) = (d-1+k)*2 by omega,pow_mul,
          div_pow]
        ring
      _ ≤ _ := (mul_le_mul_of_nonneg_left he (sq_nonneg _)).trans_eq (by ring)
  · rw [integral_const_mul]
    exact mul_le_mul_of_nonneg_left hm (by positivity)

theorem hessian_density (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a p, Near D a p → ∀ v w : V, ‖v‖ = 1 → ‖w‖ = 1 →
      ‖a-p‖^(d+3) * (∫ y, ‖secondKernel v w (a,y) * normalWeight D (coords d) y‖^2
        ∂D.surfaceMeasure) ≤ C := by
  have hp : 0 < d := by omega
  obtain ⟨M,hM,hm⟩ := mass_upper D hp
  obtain ⟨A,hA,he⟩ := second_size hp
  have hσ := sphereArea_pos hp
  refine ⟨densityCost d A M,by unfold densityCost;positivity,fun a p h v w hv hw => ?_⟩
  have hn (y) (hy : y ∈ D.boundary) : a ≠ y :=
    fun eq => (show D.ρ a < 0 from h.1).ne (eq.symm ▸ hy)
  have hc : ContinuousOn (fun y => secondKernel v w (a,y)) D.boundary := by
    intro y hy
    have hh := (firstKernel_reg v (q := (a,y)) (hn y hy)).continuousAt_fderiv (by simp)
    exact ((hh.comp (continuousAt_const.prodMk_nhds continuousAt_id)).clm_apply
      (continuousAt_const (y := (w,(0:V))))).continuousWithinAt
  have hu := density_power (k := 2) hd h hA (hm _ h.pos p) hc
    (fun y hy => by rw [show d-1+2=d+1 by omega];exact he _ _ (hn y hy) _ _ hv hw)
  rwa [show d-1+2*2 = d+3 by omega] at hu

theorem lower_densities (D : SmoothDomain d) (hd : 2 ≤ d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ a p, Near D a p →
      ‖a-p‖^(d-1) * (∫ y, ‖cauchy (coords d) d a y * normalWeight D (coords d) y‖^2
        ∂D.surfaceMeasure) ≤ C ∧
      ∀ i, ‖a-p‖^(d+1) * (∫ y, ‖firstKernel (axes d i) (a,y) * normalWeight D (coords d) y‖^2
        ∂D.surfaceMeasure) ≤ C := by
  have hp : 0 < d := by omega
  obtain ⟨M,hM,hm⟩ := mass_upper D hp
  let A := (1+(d:ℝ))*‖coords d‖
  have hA : 0 ≤ A := by unfold A; positivity
  have hσ := sphereArea_pos hp
  refine ⟨densityCost d A M,by unfold densityCost;positivity,fun a p h => ?_⟩
  have hn (y) (hy : y ∈ D.boundary) : a ≠ y :=
    fun eq => (show D.ρ a < 0 from h.1).ne (eq.symm ▸ hy)
  constructor
  · have hc : ContinuousOn (cauchy (coords d) d a) D.boundary := fun y hy =>
      (cauchy_smooth _ (hn y hy).symm).continuousAt.continuousWithinAt
    exact density_power (k := 0) hd h hA (hm _ h.pos p) hc (fun y hy =>
      (cauchy_size hp (hn y hy)).trans (div_le_div_of_nonneg_right
        (le_mul_of_one_le_left (norm_nonneg (coords d)) (show (1:ℝ) ≤ 1+d by simp)) (by positivity)))
  · intro i
    have hc : ContinuousOn (fun y => firstKernel (axes d i) (a,y)) D.boundary :=
      fun y hy => ((firstKernel_reg _ (q := (a,y)) (hn y hy)).continuousAt.comp
        (continuousAt_const.prodMk_nhds continuousAt_id)).continuousWithinAt
    have hu := density_power (k := 1) hd h hA (hm _ h.pos p) hc
      (fun y hy => by rw [show d-1+1=d by omega];exact kernel_size hp (hn y hy) _)
    rwa [show d-1+2*1 = d+1 by omega] at hu


end Szego.Geometry.Pole
