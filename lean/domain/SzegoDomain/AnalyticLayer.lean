import SzegoDomain.AnalyticDistance

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

open scoped Classical
def wallFunction (D : SmoothDomain d) (f : C(D.boundary,ℝ)) (y : V) :=
  if h : y ∈ D.boundary then f ⟨y,h⟩ else 0

lemma wallFunction_cont (D : SmoothDomain d) (f : C(D.boundary,ℝ)) :
    ContinuousOn (wallFunction D f) D.boundary := by
  rw [continuousOn_iff_continuous_domRestrict]
  have e : D.boundary.domRestrict (wallFunction D f) = f := by
    funext y
    exact dite_eq_left y.property
  rw [e]
  exact f.continuous

lemma weighted_integrable (D : SmoothDomain d) {w : V → A} (hw : Integrable w D.surfaceMeasure)
    (f : C(D.boundary,ℝ)) :
    Integrable (fun y => wallFunction D f y • w y) D.surfaceMeasure := by
  let : CompactSpace D.boundary := isCompact_iff_compactSpace.mp D.isCompact_boundary
  have hm := SmoothDomain.aestronglyMeasurable_of_continuousOn (wallFunction_cont D f)
  change Integrable (wallFunction D f • w) D.surfaceMeasure
  refine hw.bdd_smul ‖f‖ hm ?_
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [wallFunction,dite_eq_left hy]
  exact f.norm_coe_le_norm _

variable [CompleteSpace A]

def wallIntegral (D : SmoothDomain d) [CompactSpace D.boundary]
    {w : V → A} (hw : Integrable w D.surfaceMeasure) : C(D.boundary,ℝ) →L[ℝ] A := by
  let L : C(D.boundary,ℝ) →ₗ[ℝ] A :=
    { toFun := fun f => ∫ y, wallFunction D f y • w y ∂D.surfaceMeasure
      map_add' := by
        intro f g
        rw [← integral_add (weighted_integrable D hw f) (weighted_integrable D hw g)]
        apply integral_congr_ae
        filter_upwards [D.ae_mem_boundary] with y hy
        simp [wallFunction,hy,add_smul]
      map_smul' := by
        intro r f
        rw [RingHom.id_apply,← integral_smul]
        apply integral_congr_ae
        filter_upwards [D.ae_mem_boundary] with y hy
        simp [wallFunction,hy,smul_smul] }
  apply L.mkContinuous (∫ y, ‖w y‖ ∂D.surfaceMeasure)
  intro f
  change ‖∫ y, wallFunction D f y • w y ∂D.surfaceMeasure‖ ≤ _
  refine (norm_integral_le_integral_norm _).trans ?_
  rw [mul_comm,← integral_const_mul]
  apply integral_mono_ae (weighted_integrable D hw f).norm (hw.norm.const_mul _)
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [norm_smul,wallFunction,dite_eq_left hy]
  exact mul_le_mul_of_nonneg_right (f.norm_coe_le_norm _) (norm_nonneg _)

theorem layer_analytic (D : SmoothDomain d) (X : V →L[ℝ] A)
    {w : V → A} (hw : Integrable w D.surfaceMeasure) :
    AnalyticOnNhd ℝ (layer D X w) D.inner := by
  let : CompactSpace D.boundary := isCompact_iff_compactSpace.mp D.isCompact_boundary
  have hw' : Integrable (fun y => X y * w y) D.surfaceMeasure := by
    obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn X.continuous.continuousOn
    exact hw.bdd_mul X.continuous.aestronglyMeasurable
      (D.ae_mem_boundary.mono fun y hy => hC y hy)
  let L := wallIntegral D hw
  let M := wallIntegral D hw'
  let f := inversePower D.boundary
  have e (z : V) (hz : z ∈ D.inner) : layer D X w z = M (f z) - X z * L (f z) := by
    have hn : z ∉ D.boundary := (show D.ρ z < 0 from hz).ne
    have hX : X z * L (f z) =
        ∫ y, X z * (wallFunction D (f z) y • w y) ∂D.surfaceMeasure :=
      ((ContinuousLinearMap.mul ℝ A (X z)).integral_comp_comm (weighted_integrable D hw (f z))).symm
    rw [hX]
    change layer D X w z =
      (∫ y, wallFunction D (f z) y • (X y * w y) ∂D.surfaceMeasure) - _
    rw [← integral_sub (weighted_integrable D hw' (f z))
      ((weighted_integrable D hw (f z)).const_mul (X z))]
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [wallFunction,dite_eq_left hy,show f z ⟨y,hy⟩ = _ from invpow_apply _ hn ⟨y,hy⟩,
      cauchy,map_sub,smul_mul_assoc,sub_mul,smul_sub,mul_smul_comm]
  intro x hx
  have hi : AnalyticAt ℝ f x := invpow_analytic _ (show x ∉ D.boundary from
    (show D.ρ x < 0 from hx).ne)
  refine (((M.analyticAt _).comp hi).fun_sub ((X.analyticAt x).fun_mul
    ((L.analyticAt _).comp hi))).congr ?_
  exact eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => (e y hy).symm

theorem szego_analytic (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) :
    AnalyticOnNhd ℝ (szegoKernel D ha) D.inner :=
  layer_analytic D (coords d) (layer_weight_integrable D _ (szegoTrace D ha).val)

end Szego.Geometry
