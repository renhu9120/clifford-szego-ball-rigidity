import SzegoDomain.DirichletBarrier

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {f : Space d → ℝ} {r : ℝ}

lemma result_bound {x m t b w z B K L : ℝ}
    (hl : 0 ≤ L) (hx : |x| ≤ m) (h1 : |b| ≤ B) (h2 : |w| ≤ L*t)
    (h3 : t*|z| ≤ K*m) :
    |(x*x)*b - w*(2*x*z)| ≤ (B+2*L*K) * m * |x| := by
  have hm := (abs_nonneg x).trans hx
  refine (abs_sub _ _).trans ?_
  simp only [abs_mul,abs_of_pos (by norm_num : (0:ℝ) < 2)]
  have hu := mul_le_mul (mul_le_mul_of_nonneg_left hx (abs_nonneg x)) h1
    (abs_nonneg b) (by positivity)
  have hv := mul_le_mul_of_nonneg_right h2 (by positivity : 0 ≤ 2*|x| * |z|)
  have hw := mul_le_mul_of_nonneg_left h3 (by positivity : 0 ≤ 2*L*|x|)
  linarith

theorem energyFlux_bound (D : SmoothDomain d) (hd : 0 < d) (hr : 1 < r)
    {δ : ℝ} (hδ : 0 < δ) (hf : ∀ x ∈ D.inner, solvesLaplace f x) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ t : ℝ in 𝓝[>] 0, ∀ p ∈ D.boundary, ∀ M : ℝ,
      (∀ x, InCone D r p x → |f x| ≤ M) →
      |D.parallelJacobian t p * energyFlux D δ f (D.parallelMap t p)
        ((D.parallelDomain t).normal (D.parallelMap t p))| ≤
      A*M*|f (D.parallelMap t p)| := by
  obtain ⟨K,hK,hk⟩ := parallel_gradient D hd hr hf
  obtain ⟨L,hl⟩ := D.isCompact_closure_inner.isBounded.subset_closedBall 0
  obtain ⟨J,hJ⟩ := ((barrier_smooth D δ).contDiffOn (s := closedBall 0 L)).exists_lipschitzOnWith
    (by norm_num) (convex_closedBall _ _) (isCompact_closedBall _ _)
  obtain ⟨B,hB⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (form_smooth D δ).continuous.continuousOn
  obtain ⟨C,hC,hc⟩ := D.exists_abs_parallelJacobian_le
  refine ⟨C*(|B|+2*(J:ℝ)*K),by positivity,?_⟩
  filter_upwards [parallel_inside D,hk,parallel_cone D hr,self_mem_nhdsWithin] with t ht h hcone ht0
  intro p hp M hm
  let Q := D.parallelDomain t
  let y := D.parallelMap t p
  have hi := (hcone p hp).1
  have hs : |t| * D.collarLip < 1 := lt_of_le_of_lt ht.2.2 (by norm_num)
  have hy : y ∈ Q.boundary := by
    unfold Q
    rw [D.parallelDomain_boundary hs]
    exact ⟨p,hp,rfl⟩
  have hN := Q.norm_normal_of_mem_boundary hy
  have h₀ := hm _ (hcone p hp)
  have h₁ : |barrierForm D δ y (Q.normal y)| ≤ |B| := by
    have he := (barrierForm D δ y).le_opNorm (Q.normal y)
    rw [hN,mul_one,Real.norm_eq_abs] at he
    exact he.trans ((hB y (subset_closure hi)).trans (le_abs_self _))
  have h₂ : |barrier D δ y - δ^3| ≤ J*t := by
    have hj := hJ.dist_le_mul y (hl (subset_closure hi)) p (hl (wall_closure D hp))
    rw [Real.dist_eq,show barrier D δ p = δ^3 by
      rw [barrier,show D.ρ p = 0 from hp,zero_add,max_eq_left hδ.le],dist_eq_norm] at hj
    exact hj.trans (mul_le_mul_of_nonneg_left ((D.norm_parallelMap_sub_le t p).trans_eq
      (abs_of_pos (show 0 < t from ht0))) J.2)
  have h₃ := h p hp M hm _ hN
  rw [abs_mul,energyFlux_value D δ (hf _ hi)]
  refine (mul_le_mul (hc t ht.2.1 ht.2.2 p) (result_bound J.2 h₀ h₁ h₂ h₃) (abs_nonneg _) hC).trans_eq ?_
  simp only [mul_assoc]
  <;> rfl

end Szego.Geometry.NT
