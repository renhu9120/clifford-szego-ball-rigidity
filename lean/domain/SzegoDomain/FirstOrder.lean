import SzegoDomain.WallExpression

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Variation

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {U : Space d → Ops d}

theorem first_order_closed (hd : 2 ≤ d) (ha : a ∈ D.inner)
    (hs : ContDiffOn ℝ 2 U (closure D.inner))
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0) :
    (∫ y, wallExpression D ha U y ∂D.surfaceMeasure) = ((d:ℝ)-2) • U a := by
  obtain ⟨Q,τ,hQ,ht,hp,he⟩ := exhaustion_levels D ha
  have hl (i) : Level D (Q i) (τ i) := ⟨hp i,he i⟩
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hs.continuousOn
  have hb : GrowthNear D U 0 := by
    refine ⟨1,|C|+1,one_pos,by positivity,fun y _ hy _ => ?_⟩
    rw [pow_zero,one_mul]
    exact (hC y (subset_closure hy.1)).trans (by linarith [le_abs_self C])
  have hu := wall_limit hd ha Q hQ ht hl (fun x hx =>
    hs.contDiffAt (mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure)) hh hb
  have hc := wall_continuous hd ha hs
  let W := wallExpression D ha U
  have hi (P : SmoothDomain d) (h : P.boundary ⊆ closure D.inner) :
      Integrable W P.surfaceMeasure := P.integrable_of_continuousOn (hc.mono h)
  apply Model.basis_ext
  intro i j
  let L := Model.entry i j
  have hv := (L.continuous.tendsto _).comp hu
  have hw := boundary_limit hQ ht hl (L.continuous.comp_continuousOn hc)
  have hf (k) : (∫ x, (L ∘ W) x ∂(Q k).surfaceMeasure) =
      L (∫ x, W x ∂(Q k).surfaceMeasure) :=
    L.integral_comp_comm (hi _ (((wall_closure _).trans (hQ.inside k)).trans subset_closure))
  exact (L.integral_comp_comm (hi D (wall_closure D))).symm.trans
    (tendsto_nhds_unique (hw.congr' (Eventually.of_forall hf)) hv)

theorem product_reproduction (hd : 2 < d) (ha : a ∈ D.inner)
    (hs : ContDiffOn ℝ 2 U (closure D.inner))
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0)
    (hm : ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d)
      (fun y => szegoKernel D ha y * U y) x = 0) :
    (∫ y, closedKernel D ha y * U y ∂D.surfaceMeasure) = U a := by
  let G (y) := ((d:ℝ)-2) • (closedKernel D ha y * U y)
  have he : EqOn (wallExpression D ha U) G D.inner := by
    intro x hx
    have hw : (fun y => closedKernel D ha y * U y) =ᶠ[𝓝 x] fun y => szegoKernel D ha y * U y :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => congrArg (· * U y) (closed_inner D ha hy)
    have hN : closure D.inner ∈ 𝓝 x := mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure
    unfold wallExpression
    simp only [fderivWithin_of_mem_nhds hN,hw.fderiv_eq]
    have hz := hm x hx
    simp only [leftD,Function.comp_apply,pd] at hz
    rw [hz,mul_zero,add_zero]
  have hc : ContinuousOn G (closure D.inner) :=
    (continuousOn_const (c := (d:ℝ)-2)).smul ((closed_continuous D hd.le ha).mul hs.continuousOn)
  have hi := he.of_subset_closure (wall_continuous hd.le ha hs) hc subset_closure (Subset.refl _)
  have hu := first_order_closed hd.le ha hs hh
  have hw : wallExpression D ha U =ᶠ[MeasureTheory.ae D.surfaceMeasure] G :=
    D.ae_mem_boundary.mono fun y hy => hi (wall_closure D hy)
  rw [integral_congr_ae hw] at hu
  unfold G at hu
  rw [integral_smul] at hu
  exact (smul_right_inj (M := Ops d) (show (d:ℝ)-2 ≠ 0 by
    have : (2:ℝ) < d := by exact_mod_cast hd
    linarith)).mp hu


end Szego.Geometry.Variation
