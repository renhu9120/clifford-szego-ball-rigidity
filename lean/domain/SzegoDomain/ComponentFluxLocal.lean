import SzegoDomain.ComponentFluxTangent

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.ComponentFlux
open KS Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y z p a : Space 2} {C : Set (Space 2)}


def component (z : V) (i : Fin 2) (y : V) := radialForm z y (axes 2 i)

lemma component_reg (z : V) (i : Fin 2) (y : V) (hy : y ≠ z) :
    ContDiffAt ℝ ∞ (component z i) y :=
  ((radial_reg (sub_ne_zero.mpr hy)).comp y
    (show ContDiffAt ℝ ∞ (fun w => w-z) y from contDiffAt_id.sub contDiffAt_const)).clm_apply
      contDiffAt_const

lemma radial_deriv (hy : y ≠ z) :
    fderiv ℝ (radialForm z) y = fderiv ℝ radial (y-z) := by
  have hd : HasFDerivAt (fun x => x-z) (ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const z
  have he := (((radial_reg (sub_ne_zero.mpr hy)).differentiableAt (by simp)).hasFDerivAt.comp
    y hd).fderiv
  rw [ContinuousLinearMap.comp_id] at he
  exact he

lemma tangent_expansion (D : SmoothDomain 2) (hy : y ≠ z) (i : Fin 2) :
    (∑ j, along (tangent D.normal i j) (component z j) y) = -slope D z y (axes 2 i) := by
  let L := fderiv ℝ (radialForm z) y
  let N := D.normal y
  have he (j : Fin 2) : along (tangent D.normal i j) (component z j) y =
      ⟪axes 2 i,N⟫ * L (axes 2 j) (axes 2 j) -
      ⟪axes 2 j,N⟫ * L (axes 2 i) (axes 2 j) := by
    have hh := ((ContinuousLinearMap.apply ℝ ℝ (axes 2 j)).hasFDerivAt.comp y
      ((radialForm_smooth hy).differentiableAt one_ne_zero).hasFDerivAt).fderiv
    have hc : fderiv ℝ (component z j) y = (ContinuousLinearMap.apply ℝ ℝ (axes 2 j)).comp L := hh
    rw [along,hc,tangent,map_sub,map_smul,map_smul]
    rfl
  have hd : (∑ j, L (axes 2 j) (axes 2 j)) = 0 := by
    simpa only [ballDiv,L,axes,EuclideanSpace.basisFun_apply] using
      radialForm_div (by decide : 0 < 2) hy
  have hn : (∑ j, ⟪axes 2 j,N⟫ * L (axes 2 i) (axes 2 j)) = L (axes 2 i) N := by
    simpa only [map_sum,map_smul,smul_eq_mul,OrthonormalBasis.repr_apply_apply] using
      congrArg (L (axes 2 i)) ((axes 2).sum_repr N)
  simp only [he,Finset.sum_sub_distrib,← Finset.mul_sum,hd,mul_zero,zero_sub,hn]
  unfold L
  rw [radial_deriv hy]
  rfl

lemma Piece.along_int (h : Piece D C) (hz : z ∉ C) (i j : Fin 2) :
    IntegrableOn (along (tangent D.normal i j) (component z j)) C D.surfaceMeasure := by
  have hu (k l : Fin 2) : ContinuousOn (fun y => ⟪axes 2 k,D.normal y⟫ • axes 2 l) C :=
    ((innerSL ℝ (axes 2 k)).continuous.comp_continuousOn h.normal).smul (continuousOn_const (c := axes 2 l))
  have hc : ContinuousOn (tangent D.normal i j) C := (hu i j).sub (hu j i)
  have hd : ContinuousOn (fderiv ℝ (component z j)) C :=
    fun y hy => ((component_reg z j y (fun e => hz (e ▸ hy))).continuousAt_fderiv
      (by simp)).continuousWithinAt
  exact (hd.clm_apply hc).integrableOn_compact h.compact

lemma Piece.zero_deriv (h : Piece D C) (hz : z ∉ C) :
    fderiv ℝ (value D C) z = 0 := by
  rw [(h.deriv hz).fderiv]
  apply basis_zero (axes 2).toBasis
  intro i
  rw [OrthonormalBasis.coe_toBasis,ContinuousLinearMap.integral_apply
    ((h.slope_cont hz).integrableOn_compact h.compact)]
  have he : EqOn (fun y => ∑ j, along (tangent D.normal i j) (component z j) y)
      (fun y => -slope D z y (axes 2 i)) C :=
    fun y hy => tangent_expansion D (z := z) (y := y) (fun e => hz (e ▸ hy)) i
  have hu := setIntegral_congr_fun h.compact.measurableSet he (μ := D.surfaceMeasure)
  rw [integral_finsetSum _ (fun j _ => h.along_int hz i j),integral_neg] at hu
  simp only [h.tangent_zero hz (component_reg _ _) i,Finset.sum_const_zero,eq_neg_iff_add_eq_zero,
    zero_add] at hu
  exact hu

lemma Piece.constant (h : Piece D C) {U : Set V} (ho : IsOpen U)
    (hc : IsPreconnected U) (hu : U ⊆ Cᶜ) (hx : x ∈ U) (hy : y ∈ U) :
    value D C x = value D C y :=
  ho.is_const_of_fderiv_eq_zero hc (fun _ hz => (h.deriv (hu hz)).differentiableAt.differentiableWithinAt)
    (fun _ hz => h.zero_deriv (hu hz)) hx hy


end Szego.Geometry.ComponentFlux
