import SzegoDomain.AngularPotential

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Angular
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

lemma near_dist (h : Near D x p) : infDist x D.boundary = ‖x-p‖ := by
  apply le_antisymm
  · rw [← dist_eq_norm]; exact infDist_le_dist_of_mem h.2.1
  · apply (le_infDist ⟨p,h.2.1⟩).mpr
    intro y hy;rw [dist_eq_norm];exact h.2.2 _ hy

lemma positive_kernel (h : Rolling D.inner D.normal r) (hp : Near D x p)
    (hy : y ∈ D.boundary) :
    ‖x-p‖ / ‖y-x‖^2 ≤ barrierKernel D r x y := by
  have hd : Disjoint (ball x ‖x-p‖) (ball (y+r • D.normal y) r) :=
    disjoint_left.mpr fun _ hi ho => h.outer_ball _ (by rwa [D.frontier_inner]) ho
      (subset_closure (hp.ball_in hi))
  have he := (disjoint_ball_ball_iff hp.pos h.pos).mp hd
  have hu := pow_le_pow_left₀ (add_nonneg hp.pos.le h.pos.le) he 2
  rw [dist_comm,dist_eq_norm,add_sub_right_comm,norm_add_sq_real,real_inner_smul_right,
    real_inner_comm (D.normal y),norm_smul,D.norm_normal_of_mem_boundary hy,
    Real.norm_of_nonneg h.pos.le,mul_one] at hu
  have hr := h.pos
  have hxy : 0 < ‖y-x‖ := by rw [norm_sub_rev];exact hp.pos.trans_le (hp.2.2 _ hy)
  rw [barrierKernel]
  field_simp
  nlinarith [sq_nonneg ‖x-p‖]

lemma potential_nonneg (h : Rolling D.inner D.normal r) (hx : x ∈ D.inner) (S : Set V) :
    0 ≤ potential D r S x := by
  obtain ⟨p,hp⟩ := nearest D (by decide) hx
  apply integral_nonneg_of_ae
  filter_upwards [ae_restrict_of_ae D.ae_mem_boundary] with y hy
  exact (div_nonneg (norm_nonneg _) (sq_nonneg _)).trans (positive_kernel h hp hy)

theorem potential_floor (h : Rolling D.inner D.normal r) :
    ∃ c : ℝ, 0 < c ∧ ∀ x ∈ D.inner, ∀ S : Set V,
      (∀ y, dist x y < 2*infDist x D.boundary → y ∈ S) → c ≤ potential D r S x := by
  obtain ⟨R,b,hR,hb,hL⟩ := D.exists_le_surfaceMeasure_ball (by decide)
  obtain ⟨M,hM⟩ := isBounded_iff.mp D.isCompact_closure_inner.isBounded
  let k := min 1 (R/(|M|+1))
  have hk : 0 < k := by unfold k;positivity
  refine ⟨b*k/4,by positivity,fun x hx S hS => ?_⟩
  obtain ⟨p,hp⟩ := nearest D (by decide) hx
  let t := ‖x-p‖
  have ht : 0 < t := hp.pos
  have hu : t ≤ |M|+1 := by
    unfold t
    rw [← dist_eq_norm]
    linarith [hM (subset_closure hx) (wall_closure D hp.2.1),le_abs_self M]
  have hr : k*t ≤ R := by
    calc
      _ ≤ R/(|M|+1) * (|M|+1) := mul_le_mul (min_le_right _ _) hu ht.le (by positivity)
      _ = _ := div_mul_cancel₀ _ (by positivity)
  let B := ball p (k*t)
  have hh (y) (hy : y ∈ B) : dist x y < 2*t := by
    have h1 : dist p y < k*t := by rw [dist_comm];exact hy
    have h2 : dist x p = t := dist_eq_norm _ _
    linarith [dist_triangle x p y,mul_le_of_le_one_left ht.le (show k ≤ 1 from min_le_left _ _)]
  have hsub : B ⊆ S := fun y hy => hS y (by rw [near_dist hp];exact hh _ hy)
  have hi := D.integrable_of_continuousOn (kernel_cont hx r)
  have he : (∫ _ in B, (1/(4*t):ℝ) ∂D.surfaceMeasure) ≤
      ∫ y in B, barrierKernel D r x y ∂D.surfaceMeasure := by
    refine integral_mono_ae (integrable_const _) hi.integrableOn ?_
    filter_upwards [ae_restrict_mem measurableSet_ball,ae_restrict_of_ae D.ae_mem_boundary] with y hy hz
    refine le_trans ?_ (positive_kernel h hp hz)
    have hl := hh y hy
    rw [dist_comm,dist_eq_norm] at hl
    have hyx : t ≤ ‖y-x‖ := by rw [norm_sub_rev];exact hp.2.2 y hz
    change 1/(4*t) ≤ t / ‖y-x‖^2
    rw [div_le_div_iff₀ (by positivity) (by have := ht.trans_le hyx;positivity)]
    nlinarith
  have hn : 0 ≤ᵐ[D.surfaceMeasure] barrierKernel D r x :=
    D.ae_mem_boundary.mono fun _ hy => (div_nonneg ht.le (sq_nonneg _)).trans (positive_kernel h hp hy)
  have hw := setIntegral_mono_set hi.integrableOn (ae_restrict_of_ae hn) (Eventually.of_forall hsub)
  refine le_trans ?_ (he.trans hw)
  rw [setIntegral_const,smul_eq_mul]
  have hu' : b*(k*t) ≤ D.surfaceMeasure.real B := by
    simpa only [B,show 2-1=1 by decide,pow_one] using hL p hp.2.1 _ (mul_pos hk ht) hr
  refine le_trans ?_ (mul_le_mul_of_nonneg_right hu' (by positivity : (0:ℝ) ≤ 1/(4*t)))
  exact le_of_eq (by field_simp)


end Szego.Geometry.Angular
