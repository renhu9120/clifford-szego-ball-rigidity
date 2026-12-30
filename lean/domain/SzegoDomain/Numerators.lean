import SzegoDomain.HarmonicTrace

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma integral_transpose (D : SmoothDomain d) (u v : OperatorWall D) :
    trans d (∫ y, trans d (u y) * v y ∂D.surfaceMeasure) =
      ∫ y, trans d (v y) * u y ∂D.surfaceMeasure := by
  rw [← (trans d).integral_comp_comm (inner_integrable D u v)]
  apply integral_congr_ae
  filter_upwards with y
  rw [transpose_mul,transpose_twice]

lemma projected_value (D : SmoothDomain d) {x : V} (hx : x ∈ D.inner)
    (u : OperatorWall D) :
    hardyField D (coords d) (projected D u) x =
      ∫ y, trans d ((szegoTrace D hx).val y) * u y ∂D.surfaceMeasure := by
  rw [← hardy_reproducing D hx]
  have h := congrArg (trans d) (projected_pairing D u (szegoTrace D hx).property)
  rw [integral_transpose,integral_transpose] at h
  exact h.symm

def scalarInput (d : ℕ) (ψ : Space d → ℝ) (hs : ContDiff ℝ ∞ ψ) : SmoothData d :=
  ⟨fun y => ψ y • (1 : Ops d),hs.smul (contDiff_const (c := (1 : Ops d)))⟩

def scalarCoordinate (φ : SmoothData d) (l : Ops d →L[ℝ] ℝ) :=
  scalarInput d (l ∘ φ.val) (l.contDiff.comp φ.property)

lemma decompose_weighted {ι : Type*} [Fintype ι] (D : SmoothDomain d)
    (k : OperatorWall D) (φ : SmoothData d) (e : ι → Ops d) (l : ι → Ops d →L[ℝ] ℝ)
    (hr : ∀ z, ∑ j, l j z • e j = z) :
    weighted D k φ = ∑ j, rightAction D (e j) (weighted D k (scalarCoordinate φ (l j))) := by
  let u := fun j => weighted D k (scalarCoordinate φ (l j))
  have he (j) : ∀ᵐ y ∂D.surfaceMeasure,
      rightAction D (e j) (u j) y = k y * (l j (φ.val y) • e j) := by
    filter_upwards [action_ae D (e j) (u j),weighted_ae D k (scalarCoordinate φ (l j))]
      with y hy hz
    rw [hy,show u j y = _ from hz,mul_assoc]
    change k y * ((l j (φ.val y) • (1 : Ops d)) * e j) = _
    rw [smul_mul_assoc,one_mul]
  apply Lp.ext
  filter_upwards [weighted_ae D k φ,ae_all_iff.mpr he,
    Lp.coeFn_finsetSum Finset.univ (fun j => rightAction D (e j) (u j))] with y hy hz hs
  rw [hy,hs,Finset.sum_apply]
  simp_rw [hz,← Finset.mul_sum,hr]

lemma normal_action_commutes (D : SmoothDomain d) (c : Ops d) (u : OperatorWall D) :
    normalAction D (rightAction D c u) = rightAction D c (normalAction D u) := by
  apply Lp.ext
  filter_upwards [normal_ae D (rightAction D c u),normal_ae D u,action_ae D c u,
    action_ae D c (normalAction D u)] with y h1 h2 h3 h4
  rw [h1,h3,h4,h2,mul_assoc]

lemma project_decomposition {ι : Type*} [Fintype ι] (D : SmoothDomain d)
    {x : V} (hx : x ∈ D.inner) (e : ι → Ops d) (u : ι → OperatorWall D) :
    hardyField D (coords d) (projected D (∑ j, rightAction D (e j) (u j))) x =
      ∑ j, hardyField D (coords d) (projected D (u j)) x * e j := by
  let k := (szegoTrace D hx).val
  let t := (Model.trans d).compLpL 2 D.surfaceMeasure k
  let L := (ContinuousLinearMap.mul ℝ (Ops d)).lpPairing D.surfaceMeasure 2 2 t
  have hl (v : OperatorWall D) : hardyField D (coords d) (projected D v) x = L v := by
    rw [projected_value D hx]
    unfold L
    rw [ContinuousLinearMap.lpPairing_eq_integral]
    apply integral_congr_ae
    filter_upwards [(Model.trans d).coeFn_compLpL k] with y hy
    rw [show t y = Model.trans d (k y) from hy]
    rfl
  rw [hl,map_sum]
  refine Finset.sum_congr rfl fun j _ => ?_
  rw [← hl,projected_value D hx,projected_value D hx,← mul_int (inner_integrable D k (u j))]
  apply integral_congr_ae
  filter_upwards [action_ae D (e j) (u j)] with y hy
  rw [hy,mul_assoc]

end Szego.Geometry
