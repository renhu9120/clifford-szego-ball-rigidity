import SzegoDomain.RightNumerator

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def coneFilter (D : SmoothDomain d) (y : V) (r : ℝ) :=
  𝓝[{x | x ∈ D.inner ∧ dist x y < r * infDist x D.boundary}] y

def angularLimit (D : SmoothDomain d) (u : V → Ops d) (y : V) (c : Ops d) : Prop :=
  ∀ r : ℝ, 1 < r → Tendsto u (coneFilter D y r) (𝓝 c)

lemma cone_inside (D : SmoothDomain d) (y : V) (r : ℝ) :
    coneFilter D y r ≤ 𝓝[D.inner] y :=
  nhdsWithin_mono _ fun _ h => h.1

lemma cone_nonempty (D : SmoothDomain d) {y : V} (hy : y ∈ D.boundary) :
    ∃ r : ℝ, 1 < r ∧ (coneFilter D y r).NeBot := by
  obtain ⟨t₀,h₀,hside⟩ := D.exists_normal_offset
  obtain ⟨t₁,h₁,c,hc,hsep⟩ := D.exists_normal_offset_separation
  let r := 1 + c⁻¹
  have hr : 1 < r := lt_add_of_pos_right _ (inv_pos.mpr hc)
  let f := fun t : ℝ => y - t • D.normal y
  have ht : Tendsto f (𝓝[>] 0) (coneFilter D y r) := by
    apply tendsto_nhdsWithin_iff.mpr
    constructor
    · have hh : Continuous f := by unfold f;fun_prop
      simpa [f] using (hh.continuousWithinAt (s := Ioi 0) (x := 0)).tendsto
    · filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds
        (gt_mem_nhds (lt_min h₀ h₁))] with t hp h
      have ht : 0 < t := hp
      have ht' : t < min t₀ t₁ := h
      refine ⟨(hside y hy t ht (ht'.le.trans (min_le_left _ _))).1,?_⟩
      have he : dist (f t) y = t := by
        rw [dist_eq_norm,show f t - y = -(t • D.normal y) by unfold f;abel,norm_neg,
          norm_smul,Real.norm_of_nonneg ht.le,D.norm_normal_of_mem_boundary hy,mul_one]
      have hb : c * t ≤ infDist (f t) D.boundary := by
        apply (le_infDist (show D.boundary.Nonempty from ⟨y,hy⟩)).mpr
        intro z hz
        rw [dist_eq_norm]
        exact (mul_le_mul_of_nonneg_left (le_max_left _ _) hc.le).trans
          (hsep y hy z hz t ht (ht'.le.trans (min_le_right _ _))).1
      rw [he]
      apply lt_of_lt_of_le _ (mul_le_mul_of_nonneg_left hb (zero_lt_one.trans hr).le)
      unfold r
      rw [add_mul,one_mul,← mul_assoc c⁻¹,inv_mul_cancel₀ hc.ne',one_mul]
      exact lt_add_of_pos_left _ (mul_pos hc ht)
  exact ⟨r,hr,ht.neBot⟩

def prescribed (D : SmoothDomain d) (k : OperatorWall D) (U : V → Ops d) : Prop :=
  ∀ᵐ y ∂D.surfaceMeasure, ∃ c : Ops d, c * k y = 1 ∧ angularLimit D U y c

lemma prescribed_inverse (D : SmoothDomain d) {a : V} {ha : a ∈ D.inner} {U : V → Ops d}
    (h : prescribed D (szegoTrace D ha).val U) : inverseLimit D ha U := by
  filter_upwards [h,D.ae_mem_boundary] with y he hy
  obtain ⟨c,hc,ht⟩ := he
  obtain ⟨r,hr,hn⟩ := cone_nonempty D hy
  exact ⟨_,c,hn,cone_inside D y r,hc,ht r hr⟩

lemma convert_second_trace (j : Fin d) {k b c N : Ops d}
    (hn : N*N=1) (hs : Model.trans d N = N)
    (hc : c*k=1) (hb : b * (Model.trans d k * (N * gamma j)) = 1) :
    Model.trans d b * gamma j = c * N := by
  have h := congrArg (Model.trans d) hb
  rw [transpose_mul,transpose_mul,transpose_mul,transpose_twice,transpose_gamma,hs,transpose_one] at h
  have h' : Model.trans d b * (gamma j * N * k) = 1 := reverse_inverse h
  have he := congrArg (· * c) h'
  rw [mul_assoc, mul_assoc, reverse_inverse hc, mul_one, one_mul] at he
  rw [← he,← mul_assoc _ (gamma j) N,mul_assoc _ N N,hn,mul_one]

lemma prescribed_pair (D : SmoothDomain d) (j : Fin d) {a : V} {ha : a ∈ D.inner}
    {U B : V → Ops d} (hu : prescribed D (szegoTrace D ha).val U)
    (hb : prescribed D (rightBoundaryKernel D j ha) B) :
    PairTrace D.inner D.surfaceMeasure D.normal (coords d)
      U (fun x => Model.trans d (B x) * gamma j) (szegoTrace D ha).val := by
  filter_upwards [hu,hb,D.ae_mem_boundary,boundaryTurn_ae D j (szegoTrace D ha).val]
    with y h1 h2 hy h3
  obtain ⟨c,hc,hU⟩ := h1
  obtain ⟨b,hb,hB⟩ := h2
  obtain ⟨r,hr,hn⟩ := cone_nonempty D hy
  refine ⟨_,c,hn,cone_inside D y r,hc,hU r hr,?_⟩
  unfold rightBoundaryKernel at hb
  rw [h3,normal_parity,normalMatrix] at hb
  have he := convert_second_trace j (N := coords d (D.normal y))
    (by rw [cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,one_pow,one_smul])
    (transpose_coord _) hc hb
  rw [← he]
  exact (((Model.trans d).continuous.continuousAt.tendsto).comp (hB r hr)).mul tendsto_const_nhds

end Szego.Geometry
