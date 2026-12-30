import SzegoDomain.ArcMeasureExtension

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


lemma skewC2 {f : E → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 2) :
    ContDiff ℝ 1 (skewForm f i j) := by
  have h (k : Fin 2) : ContDiff ℝ 1 (pd (axes 2 k) f) :=
    (hf.fderiv_right (by norm_num : (1:ℕ∞ω)+1 ≤ 2)).clm_apply contDiff_const
  let L := fun k => (ContinuousLinearMap.smulRightL ℝ E ℝ) (innerSL ℝ (axes 2 k))
  exact ((L i).contDiff.comp (h j)).sub ((L j).contDiff.comp (h i))

lemma skewC2_zero {f : E → ℝ} (hf : ContDiff ℝ 2 f) (i j : Fin 2) (x : E) :
    ballDiv (skewForm f i j) x = 0 := by
  let L := fun k => (ContinuousLinearMap.smulRightL ℝ E ℝ) (innerSL ℝ (axes 2 k))
  have h (k l : Fin 2) := (L k).hasFDerivAt.comp x
    (pd_differentiable (hf.contDiffAt (x := x)) (axes 2 l)).hasFDerivAt
  have he (k : Fin 2) : fderiv ℝ (skewForm f i j) x (axes 2 k) (axes 2 k) =
      ⟪axes 2 i,axes 2 k⟫ • pd (axes 2 k) (pd (axes 2 j) f) x -
      ⟪axes 2 j,axes 2 k⟫ • pd (axes 2 k) (pd (axes 2 i) f) x := by
    rw [show fderiv ℝ (skewForm f i j) x = _ from ((h i j).fun_sub (h j i)).fderiv]
    rfl
  unfold ballDiv
  simp_rw [← EuclideanSpace.basisFun_apply]
  change (∑ k, fderiv ℝ (skewForm f i j) x (axes 2 k) (axes 2 k)) = 0
  simp_rw [he,(orthonormal_iff_ite.mp (axes 2).orthonormal)]
  simpa [Finset.sum_sub_distrib,ite_smul] using sub_eq_zero.mpr
    (pd_comm (hf.contDiffAt (x := x)) (axes 2 i) (axes 2 j))

lemma tangent_C2 (Ω : SmoothDomain 2) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ y, along (tangent Ω) f y ∂Ω.surfaceMeasure) = 0 := by
  rw [tangent_KS]
  have he : along (KS.tangent Ω.normal 0 1) f =ᶠ[ae Ω.surfaceMeasure]
      fun y => skewForm f 0 1 y (Ω.normal y) := by
    filter_upwards with y
    rw [along,KS.tangent,map_sub,map_smul,map_smul]
    rfl
  rw [integral_congr_ae he,← integral_inner_ballDiv Ω isOpen_univ (subset_univ _)
    (skewC2 hf 0 1).contDiffOn]
  simp_rw [skewC2_zero hf]
  rw [integral_zero]

lemma Orbit.integral_deriv (h : Orbit Ω γ) {f : E → ℝ} (hf : ContDiff ℝ 2 f) :
    (∫ y in range γ, along (tangent Ω) f y ∂Ω.surfaceMeasure) = 0 := by
  obtain ⟨z,hz⟩ := Ω.exists_neg
  have hn : z ∉ range γ := fun he => (show Ω.ρ z < 0 from hz).ne (h.piece.sub he)
  obtain ⟨χ,hχ,he,hw⟩ := h.piece.cut hn
  let F := fun y => χ y * f y
  have hh : ContDiff ℝ 2 F := (hχ.of_le (by simp)).mul hf
  rw [← integral_indicator h.piece.compact.measurableSet]
  refine Eq.trans (integral_congr_ae ?_) (tangent_C2 Ω hh)
  filter_upwards [Ω.ae_mem_boundary] with y hy
  by_cases hc : y ∈ range γ
  · have hf' : f =ᶠ[𝓝 y] F := by
      filter_upwards [he _ hc] with q hq
      simp [F,hq]
    rw [indicator_of_mem hc,along,along,hf'.fderiv_eq]
  · have hf' : F =ᶠ[𝓝 y] (fun _ => 0) := by
      filter_upwards [hw y (Or.inl ⟨hy,hc⟩)] with q hq
      simp [F,hq]
    rw [indicator_of_notMem hc,along,hf'.fderiv_eq]
    simp


end Szego.Geometry.Para.Plane.Flow
