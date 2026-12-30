import SzegoDomain.UnequalAxes

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


def value (D : SmoothDomain 2) (C : Set V) (z : V) :=
  ∫ y in C, flux D.normal z y 2 ∂D.surfaceMeasure

structure Piece (D : SmoothDomain 2) (C : Set V) : Prop where
  sub : C ⊆ D.boundary
  compact : IsCompact C
  other : IsCompact (D.boundary \ C)

lemma Piece.compl (h : Piece D C) : Piece D (D.boundary \ C) :=
  ⟨sdiff_subset,h.other,by rw [sdiff_sdiff_cancel_left h.sub];exact h.compact⟩

def radial (w : V) := (‖w‖^2)⁻¹ • innerSL ℝ w

lemma radial_reg {w : V} (hw : w ≠ 0) : ContDiffAt ℝ ∞ radial w :=
  ((contDiffAt_id.norm_sq ℝ).inv (pow_ne_zero 2 (norm_ne_zero_iff.mpr hw))).smul
    (innerSL ℝ (E := V)).contDiff.contDiffAt

lemma flux_eq (D : SmoothDomain 2) (z y : V) :
    flux D.normal z y 2 = -radial (y-z) (D.normal y) := by
  rw [flux,radial,smul_apply,innerSL_apply_apply,smul_eq_mul,← neg_sub y z,
    inner_neg_right,norm_neg,real_inner_comm]
  ring

def slope (D : SmoothDomain 2) (z y : V) :=
  (ContinuousLinearMap.apply ℝ ℝ (D.normal y)).comp (fderiv ℝ radial (y-z))

lemma flux_deriv (D : SmoothDomain 2) (hy : y ≠ z) :
    HasFDerivAt (fun x => flux D.normal x y 2) (slope D z y) z := by
  have hh := ((radial_reg (sub_ne_zero.mpr hy)).differentiableAt (by simp)).hasFDerivAt
  have hd : HasFDerivAt (fun x => y-x) (-(ContinuousLinearMap.id ℝ V)) z :=
    (hasFDerivAt_id (𝕜 := ℝ) z).const_sub y
  have hm := ((ContinuousLinearMap.apply ℝ ℝ (D.normal y)).hasFDerivAt.comp z
    (hh.comp z hd)).fun_neg
  simp_rw [flux_eq]
  refine hm.congr_fderiv ?_
  ext w : 1
  simp [slope]

lemma Piece.normal (h : Piece D C) : ContinuousOn D.normal C :=
  D.continuousOn_normal.mono (fun _ hy => D.gradient_ne_zero _ (h.sub hy))

lemma Piece.cont (h : Piece D C) (hz : z ∉ C) :
    ContinuousOn (fun y => flux D.normal z y 2) C := by
  simp_rw [flux_eq]
  have hr : ContinuousOn (fun y => radial (y-z)) C :=
    fun y hy => (radial_reg (sub_ne_zero.mpr (show y ≠ z from fun e => hz (e ▸ hy)))).continuousAt
      |>.comp_continuousWithinAt (f := fun y : V => y-z) (show ContinuousWithinAt (fun y : V => y-z) C y from continuousWithinAt_id.sub continuousWithinAt_const)
  exact (hr.clm_apply h.normal).neg

lemma Piece.slope_cont (h : Piece D C) (hz : z ∉ C) : ContinuousOn (slope D z) C := by
  have he := (ContinuousLinearMap.apply ℝ ℝ (E' := V)).continuous.comp_continuousOn h.normal
  have hr : ContinuousOn (fun y => fderiv ℝ radial (y-z)) C := by
    intro y hy
    have hn : y ≠ z := fun e => hz (e ▸ hy)
    exact ((radial_reg (sub_ne_zero.mpr hn)).continuousAt_fderiv (by simp)).comp_continuousWithinAt (f := fun y : V => y-z)
      (show ContinuousWithinAt (fun y : V => y-z) C y from continuousWithinAt_id.sub continuousWithinAt_const)
  exact he.clm_comp hr

lemma Piece.slope_bound (h : Piece D C) (hz : z ∉ C) :
    ∃ (S : Set V) (K : ℝ), S ∈ 𝓝 z ∧ S ⊆ Cᶜ ∧ ∀ y ∈ C, ∀ x ∈ S, ‖slope D x y‖ ≤ K := by
  obtain ⟨r,hr,hs⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (h.compact.isClosed.isOpen_compl.mem_nhds hz)
  let S := closedBall z r
  have hc : ContinuousOn (fun p : V × V => slope D p.1 p.2) (S ×ˢ C) := by
    intro p hp
    have hn : p.2 ≠ p.1 := fun e => hs hp.1 (e ▸ hp.2)
    have h₁ := (ContinuousLinearMap.apply ℝ ℝ (E' := V)).continuous.comp_continuousOn h.normal
    have h₂ : ContinuousAt (fun q : V × V => fderiv ℝ radial (q.2-q.1)) p :=
      ((radial_reg (sub_ne_zero.mpr hn)).continuousAt_fderiv (by simp)).comp (f := fun q : V × V => q.2-q.1)
        (show ContinuousAt (fun q : V × V => q.2-q.1) p from continuousAt_snd.sub continuousAt_fst)
    exact ((h₁ p.2 hp.2).comp (s := S ×ˢ C) continuousWithinAt_snd (fun _ hy => hy.2)).clm_comp
      h₂.continuousWithinAt
  obtain ⟨K,hK⟩ := ((isCompact_closedBall _ _).prod h.compact).exists_bound_of_continuousOn hc
  exact ⟨S,K,closedBall_mem_nhds z hr,hs,fun y hy x hx => hK (x,y) ⟨hx,hy⟩⟩

lemma Piece.deriv (h : Piece D C) (hz : z ∉ C) :
    HasFDerivAt (value D C) (∫ y in C, slope D z y ∂D.surfaceMeasure) z := by
  obtain ⟨S,K,hs,hh,hb⟩ := h.slope_bound hz
  have hm := h.compact.measurableSet
  refine hasFDerivAt_integral_of_dominated_of_fderiv_le
    (F := fun x y => flux D.normal x y 2) (F' := slope D) (bound := fun _ => K) hs
    (eventually_of_mem hs fun _ hx => (h.cont (hh hx)).aestronglyMeasurable hm)
    ((h.cont hz).integrableOn_compact h.compact)
    ((h.slope_cont hz).aestronglyMeasurable hm)
    ((ae_restrict_mem hm).mono hb) (integrable_const _) ?_
  exact (ae_restrict_mem hm).mono fun y hy x hx =>
    flux_deriv D (fun e => hh hx (e ▸ hy))


end Szego.Geometry.ComponentFlux
