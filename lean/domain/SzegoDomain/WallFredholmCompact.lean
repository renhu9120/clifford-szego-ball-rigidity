import SzegoDomain.WeakCompact
import SzegoDomain.JumpPairAdjoint

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Fredholm
open Szego.Model KS.Weak
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d}
variable {u v : WallMap D} {K : Family d} {t : ℝ}


lemma oscillation (D : SmoothDomain d) (hd : 2 ≤ d) (h : WeakFamily d K) (ht : 0 < t)
    {δ : ℝ} (hδ : 0 < δ) :
    ∃ r : ℝ, 0 < r ∧ ∀ x y : D.boundary, dist x y < r →
      ∀ u ∈ closedBall (0:WallMap D) 1,
        dist (h.op D hd t ht.le u x) (h.op D hd t ht.le u y) ≤ δ := by
  let M := D.surfaceMeasure.real univ
  have hm : 0 ≤ M := measureReal_nonneg
  let ε := δ/(M+1)
  have he : 0 < ε := by unfold ε;positivity
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((D.isCompact_boundary.prod D.isCompact_boundary).uniformContinuousOn_of_continuous
      (h.smooth ht).continuous.continuousOn) ε he
  refine ⟨r,hr,fun x y hh u hv => ?_⟩
  have h1 (z : V) (hz : z ∈ D.boundary) : ‖K t (x.val,z) - K t (y.val,z)‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hu (x,z) ⟨x.property,hz⟩ (y,z) ⟨y.property,hz⟩
      (by simp only [Prod.dist_eq,dist_self];exact max_lt hh hr)).le
  rw [dist_eq_norm,h.op_apply,h.op_apply,applyKernel,applyKernel,← integral_sub
    (h.integrable hd ht.le u x.property) (h.integrable hd ht.le u y.property)]
  refine le_trans (norm_integral_le_of_norm_le_const (C := ε) ?_) ?_
  · filter_upwards [D.ae_mem_boundary] with z hz
    rw [← sub_mul,zeroOff_on _ hz]
    exact (norm_mul_le _ _).trans ((mul_le_of_le_one_right (norm_nonneg _)
      ((u.norm_coe_le_norm _).trans (mem_closedBall_zero_iff.mp hv))).trans (h1 z hz))
  · change δ/(M+1) * M ≤ δ
    rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
    linarith

theorem regular_compact (D : SmoothDomain d) (hd : 2 ≤ d) (h : WeakFamily d K) (ht : 0 < t) :
    IsCompactOperator (h.op D hd t ht.le) := by
  classical
  let L := h.op D hd t ht.le
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    L.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  suffices htb : TotallyBounded (L '' closedBall (0:WallMap D) 1) from
    isCompact_iff_totallyBounded_isComplete.mpr ⟨htb.closure,isClosed_closure.isComplete⟩
  refine (Metric.totallyBounded_iff (s := L '' closedBall (0:WallMap D) 1)).mpr ?_
  intro ε hε
  let δ := ε/4
  have hδ : 0 < δ := by unfold δ;positivity
  obtain ⟨r,hr,hosc⟩ := oscillation D hd h ht hδ
  obtain ⟨S,_,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded
    (isCompact_univ (X := D.boundary)).totallyBounded r hr
  let _ : Fintype S := hfin.fintype
  let g : WallMap D → S → Ops d := fun u p => L u p
  let E := closedBall (0:WallMap D) 1
  have hb : g '' E ⊆ closedBall 0 ‖L‖ := by
    rintro _ ⟨u,hu,rfl⟩
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (norm_nonneg _)]
    exact fun p => ((L u).norm_coe_le_norm _).trans ((L.le_opNorm _).trans
      (mul_le_of_le_one_right (norm_nonneg _) (show ‖u‖ ≤ 1 from (dist_zero_right u).symm.trans_le (mem_closedBall.mp hu))))
  have htb : TotallyBounded (g '' E) := (isCompact_closedBall _ _).totallyBounded.subset hb
  refine transfer_cover E L g hδ htb ?_
  intro u hu v hv hnear
  refine lt_of_le_of_lt ((ContinuousMap.dist_le (by positivity : 0 ≤ 3*δ)).mpr ?_)
    (show 3*δ < ε by unfold δ; linarith)
  intro y
  obtain ⟨x,hx,hdx⟩ := mem_iUnion₂.mp (hcover (mem_univ y))
  have h₁ : dist (L u y) (L u x) ≤ δ := hosc y x hdx u hu
  have h₂ : dist (L v y) (L v x) ≤ δ := hosc y x hdx v hv
  have h₃ : dist (L u x) (L v x) < δ :=
    (dist_le_pi_dist (g u) (g v) (⟨x,hx⟩ : S)).trans_lt hnear
  rw [dist_comm] at h₂
  linarith [dist_triangle (L u y) (L u x) (L v y),
    dist_triangle (L u x) (L v x) (L v y)]

theorem compact (D : SmoothDomain d) (hd : 2 ≤ d) (h : WeakFamily d K) :
    IsCompactOperator (h.op D hd 0 le_rfl) := by
  apply isCompactOperator_of_tendsto (h.limit D hd)
  filter_upwards [self_mem_nhdsWithin] with t ht
  exact regular_compact D hd h (abs_pos.mpr (show 0 < t from ht).ne')


end Szego.Geometry.KS.Fredholm
