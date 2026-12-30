import SzegoDomain.ParaMain

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma dense_input (D : SmoothDomain (n+1)) {u : OperatorWall D}
    (hu : ∀ᵐ y ∂D.surfaceMeasure, u y ∈ evenAlg (n+1)) :
    toHilbert D u ∈ closure (range (fun φ : Data n => toHilbert D (inputLp D φ))) := by
  have hm := wall_l2 D (f := fun _ => (1 : Ops (n+1))) continuousOn_const
  let k := hm.toLp _
  have hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y) := by
    filter_upwards [hm.coeFn_toLp] with y hy
    rw [show k y = 1 from hy]
    exact isUnit_one
  let f := fun v => toHilbert D (evenWall D v)
  have hf : Continuous f := (toHilbert D).continuous.comp (evenWall D).continuous
  have hs : range (weighted D k) ⊆
      f ⁻¹' closure (range (fun φ : Data n => toHilbert D (inputLp D φ))) := by
    rintro _ ⟨φ,rfl⟩
    have e : evenWall D (weighted D k φ) = inputLp D (fromData φ) := by
      apply Lp.ext
      filter_upwards [evenWall_ae D (weighted D k φ),weighted_ae D k φ,hm.coeFn_toLp,
        inputLp_ae D (fromData φ)] with y hy hφ hk' he
      rw [hy,hφ,show k y = 1 from hk',one_mul,he]
      exact (encode_decode _).symm
    exact subset_closure (mem_range.mpr ⟨fromData φ,congrArg (toHilbert D) e.symm⟩)
  have h : f u ∈ closure (range (fun φ : Data n => toHilbert D (inputLp D φ))) :=
    closure_minimal hs (isClosed_closure.preimage hf) (weighted_dense D k hk u)
  unfold f at h
  rwa [(evenWall_fixed D u).mpr hu] at h

lemma dual_orthogonal {H J : Type*} [NormedAddCommGroup H] [InnerProductSpace ℝ H]
    {v w : H} {f : J → H} (hd : v ∈ closure (range f))
    (h : ∀ j, ∃ u : H, ⟪u,f j-u⟫ = 0 ∧ ⟪u,v⟫ = ⟪f j,v⟫ ∧ ⟪u,w⟫ = 0) :
    ⟪v,w⟫ = 0 := by
  have hs : range f ⊆ {x | |⟪v,w⟫| ≤ ‖x-v‖ * ‖w‖} := by
    rintro _ ⟨j,rfl⟩
    obtain ⟨u,h0,hv,hw⟩ := h j
    have hu : ‖u‖^2 ≤ ‖f j‖^2 := by
      have hn := norm_sub_sq_real (f j) u
      rw [inner_sub_right,real_inner_self_eq_norm_sq,real_inner_comm] at h0
      nlinarith [sq_nonneg ‖f j-u‖]
    have hn : ‖v-u‖ ≤ ‖f j-v‖ := by
      rw [norm_sub_rev]
      apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
      rw [norm_sub_sq_real,norm_sub_sq_real,hv]
      linarith
    have he := abs_real_inner_le_norm (v-u) w
    rw [inner_sub_left,hw,sub_zero] at he
    exact he.trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _))
  have he : |⟪v,w⟫| ≤ ‖v-v‖ * ‖w‖ :=
    closure_minimal hs (isClosed_le continuous_const (by fun_prop)) hd
  simpa using he

theorem unweighted_test (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} {ha : a ∈ D.inner} (h : Unweighted D ha) (φ : Data n) :
    ∃ u : OperatorWall D,
      ⟪toHilbert D u,toHilbert D (inputLp D φ) - toHilbert D u⟫ = 0 ∧
      ∀ᵐ y ∂D.surfaceMeasure, (szegoTrace D ha).val y * u y =
        szegoProjection D (weightLp D ha φ) y := by
  obtain ⟨h1,h2,h3⟩ := h.2 φ
  let u := ((encode n).comp_memLp' h1).toLp _
  have he : encode n ∘ firstTerm D ha φ =ᶠ[ae D.surfaceMeasure] u :=
    ((encode n).comp_memLp' h1).coeFn_toLp.symm
  refine ⟨u,?_,?_⟩
  · have hv : encode n ∘ secondTerm D ha φ =ᶠ[ae D.surfaceMeasure] (inputLp D φ-u : OperatorWall D) := by
      filter_upwards [h.1,he,inputLp_ae D φ,decomposition D hd ha φ,
        Lp.coeFn_sub (inputLp D φ) u] with y hy hu hi heq hs
      rw [hs,Pi.sub_apply,hi,← hu]
      change encode n _ = encode n (φ.val y) - encode n (firstTerm D ha φ y)
      rw [← map_sub,← heq hy,add_sub_cancel_left]
    rw [← map_sub,inner_transfer D he hv,h3,mul_zero]
  · filter_upwards [h.1,he,encode_terms D ha φ,trace_even D (Nat.succ_pos _) ha]
      with y hy hu ht hk
    have hi : IsUnit ((szegoTrace D ha).val y) := by
      have h' := (encode_unit_iff _).mpr hy
      rwa [leftBoundary,Function.comp_apply,encode_of_mem hk] at h'
    rw [← hu,Function.comp_apply,(ht hy).2.1,firstBoundaryTerm,← mul_assoc,
      Ring.mul_inverse_cancel _ hi,one_mul]

end Para
end Szego.Geometry
