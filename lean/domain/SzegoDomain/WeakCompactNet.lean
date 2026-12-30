import SzegoDomain.WeakCompactBound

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

lemma transfer_cover {X Y Z : Type} [Nonempty X] [PseudoMetricSpace Y] [PseudoMetricSpace Z]
    (E : Set X) (f : X → Y) (g : X → Z) {ε δ : ℝ} (hδ : 0 < δ)
    (hg : TotallyBounded (g '' E))
    (he : ∀ x ∈ E, ∀ y ∈ E, dist (g x) (g y) < δ → dist (f x) (f y) < ε) :
    ∃ F : Set Y, F.Finite ∧ f '' E ⊆ ⋃ y ∈ F, ball y ε := by
  classical
  obtain ⟨S,hs,hfin,hcover⟩ := Metric.finite_approx_of_totallyBounded hg δ hδ
  have h (z : S) : ∃ x ∈ E, g x = z.val := hs z.property
  choose v hv hv' using h
  have : Finite S := hfin
  refine ⟨range (f ∘ v),finite_range _,?_⟩
  rintro _ ⟨x,hx,rfl⟩
  obtain ⟨z,hz,ht⟩ := mem_iUnion₂.mp (hcover ⟨x,hx,rfl⟩)
  let a : S := ⟨z,hz⟩
  refine mem_iUnion₂.mpr ⟨_,mem_range_self a,he x hx (v a) (hv a) ?_⟩
  rw [hv']
  exact ht

lemma wall_l1 {u : OperatorWall D} (hu : u ∈ closedBall (0:OperatorWall D) 1) :
    sizeOne D u ≤ ‖oneLp D‖ :=
  (sizeOne_bound D u).trans (mul_le_of_le_one_right (norm_nonneg _) (mem_closedBall_zero_iff.mp hu))

lemma kernel_norm {B : ℝ} (hB : 0 ≤ B)
    (hb : ∀ y ∈ D.boundary, ‖K x y‖ ≤ B)
    (hu : u ∈ closedBall (0:OperatorWall D) 1) :
    ‖applyK D K u x‖ ≤ B*‖oneLp D‖ := by
  refine le_trans ?_ (mul_le_mul_of_nonneg_left (wall_l1 hu) hB)
  unfold sizeOne
  rw [← integral_const_mul]
  refine norm_integral_le_of_norm_le (((Lp.memLp u).integrable (by norm_num)).norm.const_mul B) ?_
  filter_upwards [D.ae_mem_boundary] with y hy
  exact (norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right (hb _ hy) (norm_nonneg _))

lemma kernel_row (h : Schur D K A) (hx : x ∈ D.boundary)
    (hc : ContinuousOn (Function.uncurry K) (D.boundary ×ˢ D.boundary)) (u : OperatorWall D) :
    Integrable (fun y => K x y * u y) D.surfaceMeasure := by
  have hC : ContinuousOn (K x) D.boundary :=
    hc.comp (continuousOn_const.prodMk continuousOn_id) (fun _ hy => ⟨hx,hy⟩)
  exact (wall_l2 D hC).integrable_mul (Lp.memLp u)

lemma kernel_osc (h : Schur D K A) (hc : ContinuousOn (Function.uncurry K) (D.boundary ×ˢ D.boundary))
    {δ : ℝ} (hδ : 0 < δ) : ∃ r : ℝ, 0 < r ∧
    ∀ x ∈ D.boundary, ∀ y ∈ D.boundary, dist x y < r →
      ∀ u ∈ closedBall (0:OperatorWall D) 1, dist (applyK D K u x) (applyK D K u y) ≤ δ := by
  let ε := δ/(‖oneLp D‖+1)
  have he : 0 < ε := by unfold ε; positivity
  obtain ⟨r,hr,hu⟩ := Metric.uniformContinuousOn_iff.mp
    ((D.isCompact_boundary.prod D.isCompact_boundary).uniformContinuousOn_of_continuous hc) ε he
  refine ⟨r,hr,fun x hx y hy hh u hv => ?_⟩
  have h1 (z : V) (hz : z ∈ D.boundary) : ‖K x z - K y z‖ ≤ ε := by
    rw [← dist_eq_norm]
    exact (hu (x,z) ⟨hx,hz⟩ (y,z) ⟨hy,hz⟩
      (by simp only [Prod.dist_eq,dist_self];exact max_lt hh hr)).le
  rw [dist_eq_norm,applyK,applyK,← integral_sub (kernel_row h hx hc u) (kernel_row h hy hc u)]
  simp only [← sub_mul]
  refine (kernel_norm (K := fun _ z => K x z - K y z) (x := x) he.le h1 hv).trans ?_
  unfold ε
  rw [div_mul_eq_mul_div,div_le_iff₀ (by positivity)]
  linarith


end Szego.Geometry.KS.Weak
