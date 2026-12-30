import SzegoDomain.Regularized

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}
variable [CompleteSpace A]
open scoped Classical

lemma remainder_off (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {H F : V → A} (hf : ContinuousOn F D.boundary)
    (hH : ∀ y ∈ D.boundary, H y = X (D.normal y) * F y)
    {z : V} (hz : z ∉ D.boundary) :
    (∫ y, remainderKernel D X H z y ∂D.surfaceMeasure) =
      layer D X F z - (if z ∈ D.inner then sphereArea d else 0) • H z := by
  have he : (remainderKernel D X H z) =ᶠ[ae D.surfaceMeasure]
      fun y => cauchy X d z y * F y - cauchy X d z y * X (D.normal y) * H z := by
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [remainderKernel, mul_sub, hH y hy, ← mul_assoc _ _ (F y),
      mul_assoc (cauchy X d z y) _ (X (D.normal y)), cliff_sq fr,
      D.norm_normal_of_mem_boundary hy, one_pow, one_smul,mul_one]
  have hk : ContinuousOn (cauchy X d z) D.boundary := fun y hy =>
    (cauchy_smooth X (fun e : y = z => hz (e ▸ hy))).continuousAt.continuousWithinAt
  obtain ⟨hi,hm⟩ := clifford_flux D hd fr hz
  have hiF : Integrable (fun y => cauchy X d z y * F y) D.surfaceMeasure :=
    D.integrable_of_continuousOn (hk.mul hf)
  have eq : (∫ y, cauchy X d z y * X (D.normal y) * H z ∂D.surfaceMeasure) =
      (∫ y, cauchy X d z y * X (D.normal y) ∂D.surfaceMeasure) * H z :=
    ((ContinuousLinearMap.mul ℝ A).flip (H z)).integral_comp_comm hi
  rw [integral_congr_ae he, integral_sub hiF (hi.mul_const (H z)),eq,hm,smul_mul_assoc,one_mul]
  rfl

/-- Jump across the entire wall, for a C¹ density with a continuous exterior value. -/
theorem layer_jump [FiniteDimensional ℝ A] (D : SmoothDomain d) (hd : 2 ≤ d)
    (fr : Szego.Frame (axes d) X)
    {F : V → A} (hf : ∀ y ∈ D.boundary, ContDiffAt ℝ 1 F y)
    {Q : V → A} (hq : ContinuousOn Q (closure D.outer))
    (poles : ∀ z ∉ closure D.inner, layer D X F z = Q z) :
    ∃ G : V → A, ContinuousOn G (closure D.inner) ∧
      (∀ x ∈ D.inner, ContDiffAt ℝ 2 G x) ∧
      (∀ x ∈ D.inner, leftD (axes d) (X ∘ axes d) G x = 0) ∧
      ∀ x ∈ frontier D.inner, G x = sphereArea d • (X (D.normal x) * F x) + Q x := by
  obtain ⟨H,L,hL,hH⟩ := extend_density D X hf
  let R := fun z => ∫ y, remainderKernel D X H z y ∂D.surfaceMeasure
  have hc : Continuous R := (regularized_continuous D hd X hL).2
  have hF : ContinuousOn F D.boundary := fun y hy => (hf y hy).continuousAt.continuousWithinAt
  have ho {t : V} (ht : t ∉ D.boundary) := remainder_off D (by omega : 0 < d) fr hF hH ht
  let G := fun z => R z + sphereArea d • H z
  have hG : Continuous G := hc.add (continuous_const.smul hL.continuous)
  have hinner (z : V) (hz : z ∈ D.inner) :
      ContDiffAt ℝ ∞ G z ∧ leftD (axes d) (X ∘ axes d) G z = 0 := by
    have eq : G =ᶠ[𝓝 z] layer D X F := by
      filter_upwards [D.isOpen_inner.mem_nhds hz] with t ht
      have hn : t ∉ D.boundary := (show D.ρ t < 0 from ht).ne
      change R t + _ = _
      rw [show R t = _ from ho hn,ite_eq_left ht,sub_add_cancel]
    obtain ⟨hs,hm⟩ := layer_inner D (by omega) fr (D.integrable_of_continuousOn hF) hz
    refine ⟨hs.congr_of_eventuallyEq eq,?_⟩
    unfold leftD pd
    rw [eq.fderiv_eq]
    exact hm
  refine ⟨G,hG.continuousOn,fun z hz => (hinner z hz).1.of_le (by simp),
    fun z hz => (hinner z hz).2,?_⟩
  have hout : EqOn R Q D.outer := by
    intro z hz
    have hp : 0 < D.ρ z := hz
    have hn : z ∉ closure D.inner := by rw [D.closure_inner];exact not_le.mpr hp
    rw [show R z = _ from ho hp.ne',ite_eq_right (show z ∉ D.inner from fun h => hn (subset_closure h)),zero_smul,
      sub_zero, poles z hn]
  have hwall := hout.of_subset_closure hc.continuousOn hq subset_closure (Subset.refl _)
  rw [D.frontier_inner]
  intro y hy
  have hb : y ∈ closure D.outer := by rw [D.closure_outer];exact (show D.ρ y = 0 from hy).ge
  change R y + _ = _
  rw [hwall hb,hH y hy,add_comm]

/-- The exterior pole tests alone suffice for the regular companion. -/
theorem companion_from_poles [FiniteDimensional ℝ A] (D : SmoothDomain d) (hd : 2 ≤ d)
    (fr : Szego.Frame (axes d) X) {a : V} (ha : a ∈ D.inner)
    {F : V → A} (hf : ∀ y ∈ D.boundary, ContDiffAt ℝ 1 F y)
    (poles : ∀ z ∉ closure D.inner, layer D X F z = cauchy X d z a) :
    Companion D.inner a D.normal (sphereArea d) (axes d) X F := by
  have hneg : ContinuousOn (-cauchy X d a) (closure D.outer) := by
    rw [D.closure_outer]
    intro y hy
    have ne : y ≠ a := fun h => (show D.ρ a < 0 from ha).not_ge (h ▸ hy)
    exact (cauchy_smooth X ne).continuousAt.neg.continuousWithinAt
  obtain ⟨G,c,s,l,t⟩ := layer_jump D hd fr hf hneg (fun z hz =>
    (poles z hz).trans (cauchy_swap X z a))
  exact ⟨G,c,s,l,fun y hy => by rw [t y hy,Pi.neg_apply,sub_eq_add_neg]⟩

end Szego.Geometry
