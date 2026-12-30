import SzegoDomain.WeakCompactNet

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.KS.Weak
open Szego.Model
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {x y : Space d} {f g : Space d → Ops d}
variable {u v : OperatorWall D} {A B : ℝ}


variable {K L : Space d → Space d → Ops d}

theorem Schur.compact_continuous (h : Schur D K A)
    (hc : ContinuousOn (Function.uncurry K) (D.boundary ×ˢ D.boundary)) :
    IsCompactOperator h.operator := by
  classical
  apply (isCompactOperator_iff_isCompact_closure_image_closedBall
    h.operator.toLinearMap (by norm_num : (0:ℝ)<1)).mpr
  refine isCompact_iff_totallyBounded_isComplete.mpr
    ⟨TotallyBounded.closure ?_,isClosed_closure.isComplete⟩
  rw [Metric.totallyBounded_iff]
  intro ε hε
  let δ := ε/(4*(‖oneLp D‖+1))
  have hd : 0 < δ := by unfold δ;positivity
  obtain ⟨r,hr,hosc⟩ := kernel_osc h hc hd
  obtain ⟨S,hs,hfin,hcover⟩ :=
    Metric.finite_approx_of_totallyBounded D.isCompact_boundary.totallyBounded r hr
  let _ : Fintype S := hfin.fintype
  let g : OperatorWall D → S → Ops d := fun u p => applyK D K u p
  obtain ⟨B,hB⟩ := (D.isCompact_boundary.prod D.isCompact_boundary).exists_bound_of_continuousOn hc
  let E := closedBall (0:OperatorWall D) 1
  have hb : g '' E ⊆ closedBall 0 (|B| * ‖oneLp D‖) := by
    rintro _ ⟨u,hu,rfl⟩
    rw [mem_closedBall_zero_iff,pi_norm_le_iff_of_nonneg (by positivity)]
    exact fun p => kernel_norm (abs_nonneg B) (fun y hy =>
      (hB (p,y) ⟨hs p.property,hy⟩).trans (le_abs_self B)) hu
  have htb : TotallyBounded (g '' E) :=
    (isCompact_closedBall _ _).totallyBounded.subset hb
  refine transfer_cover E h.operator g hd htb ?_
  intro u hu v hv hnear
  have he : ∀ᵐ y ∂D.surfaceMeasure, ‖(h.operator u - h.operator v : OperatorWall D) y‖ ≤
      (3*δ)*‖oneLp D y‖ := by
    have hone : (oneLp D : V → ℝ) =ᶠ[ae D.surfaceMeasure] fun _ => 1 :=
      (memLp_const (p := 2) (1:ℝ)).coeFn_toLp
    filter_upwards [D.ae_mem_boundary,Lp.coeFn_sub (h.operator u) (h.operator v),
      h.operator_ae u,h.operator_ae v,hone] with y hy hsub h₁ h₂ h₀
    rw [hsub,Pi.sub_apply,h₁,h₂,h₀,norm_one,mul_one,← dist_eq_norm]
    obtain ⟨x,hx,hdx⟩ := mem_iUnion₂.mp (hcover hy)
    have h₃ := hosc y hy x (hs hx) hdx u hu
    have h₄ := hosc y hy x (hs hx) hdx v hv
    have h₅ : dist (applyK D K u x) (applyK D K v x) < δ :=
      (dist_le_pi_dist (g u) (g v) (⟨x,hx⟩ : S)).trans_lt hnear
    have h₆ := dist_triangle (applyK D K u y) (applyK D K u x) (applyK D K v y)
    have h₇ := dist_triangle (applyK D K u x) (applyK D K v x) (applyK D K v y)
    rw [dist_comm] at h₄
    linarith
  rw [dist_eq_norm]
  refine (Lp.norm_le_mul_norm_of_ae_le_mul he).trans_lt ?_
  have hw : δ*(4*(‖oneLp D‖+1)) = ε := div_mul_cancel₀ _ (by positivity)
  nlinarith [norm_nonneg (oneLp D)]


end Szego.Geometry.KS.Weak
