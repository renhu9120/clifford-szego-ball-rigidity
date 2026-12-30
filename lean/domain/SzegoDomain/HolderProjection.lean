import SzegoDomain.InverseIntegrability

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

lemma holder_mul (D : SmoothDomain d) {β : ℝ} {f g : V → Ops d}
    (hf : HolderWall D β f) (hg : HolderWall D β g)
    (hc : ContinuousOn f D.boundary) (hd : ContinuousOn g D.boundary) :
    HolderWall D β (fun y => f y * g y) := by
  obtain ⟨C,hC,h⟩ := hf
  obtain ⟨L,hL,h'⟩ := hg
  obtain ⟨A,hA⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  obtain ⟨B,hB⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hd
  refine ⟨C*|B| + |A| * L,by positivity,?_⟩
  intro x hx y hy
  refine (product_diff _ _ _ _).trans ?_
  rw [add_mul,mul_right_comm C,mul_assoc |A|]
  exact add_le_add (mul_le_mul (h x hx y hy) ((hB x hx).trans (le_abs_self B))
    (norm_nonneg _) (by positivity)) (mul_le_mul ((hA y hy).trans (le_abs_self A))
    (h' x hx y hy) (norm_nonneg _) (abs_nonneg _))

lemma holder_projection (D : SmoothDomain d) (hd : 2 < d) (v : OperatorWall D)
    {g : V → Ops d} (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] g)
    (hc : ContinuousOn g D.boundary) (hl : HolderWall D (1/2) g) :
    MemLp (szegoProjection D v : V → Ops d) ⊤ D.surfaceMeasure := by
  have hn := normal_c1 D hd.le
  obtain ⟨L,hL,h⟩ := holder_mul D
    (holder_of_c1 D (by norm_num : (0:ℝ)<1/2) (by norm_num) hn) hl
      (fun _ hx => (hn _ hx).continuousAt.continuousWithinAt) hc
  obtain ⟨K,hK,hp⟩ := projection_bound D hd (χ := fun _ => 1)
    contDiff_const (fun _ => ⟨zero_le_one,le_rfl⟩)
  let M := ‖coords d‖*L
  have hM : 0 ≤ M := by unfold M;positivity
  have hdr : (2:ℝ) < d := by exact_mod_cast hd
  obtain ⟨B,hB,hb⟩ := D.exists_integral_rpow_neg_le (by omega : 0 < d)
    (α := (d:ℝ)-1-1/2) (by linarith) (by linarith)
  apply MemLp.of_bound (Lp.aestronglyMeasurable _) (K*(M*B + ‖v‖))
  suffices H : Costs D (fun _ => 1) v (M*B) from
    (hp v _ (mul_nonneg hM hB) H).mono fun _ hy => hy rfl
  intro x hx _
  let b := normalMatrix D x * g x
  let F := fun y => ‖y-x‖^(-((d:ℝ)-1-1/2))
  have hi : Integrable (fun y => M*F y) D.surfaceMeasure := (hb x).1.const_mul _
  have he : ∀ᵐ y ∂D.surfaceMeasure, ‖radialCost D v x b y‖ ≤ M*F y := by
    filter_upwards [hv,D.ae_mem_boundary,(smooth_surface D hd.le).nonatomic x
      (by rwa [D.frontier_inner])] with y hy hz hne
    rw [radialCost,hy,Real.norm_of_nonneg (by positivity)]
    have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hne)
    have hsq : normalMatrix D y * normalMatrix D y = 1 := by
      rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hz,one_pow,one_smul]
    have ht : ‖g y-normalMatrix D y*b‖ ≤ M*‖x-y‖^(1/2:ℝ) := by
      rw [show g y - normalMatrix D y*b = normalMatrix D y * (normalMatrix D y*g y-b) by
        rw [mul_sub,← mul_assoc (normalMatrix D y) (normalMatrix D y),hsq,one_mul],norm_sub_rev x y]
      unfold M
      rw [mul_assoc]
      exact (norm_mul_le _ _).trans (mul_le_mul (normal_size D hz) (h y hz x hx)
        (norm_nonneg _) (norm_nonneg (coords d)))
    refine (mul_le_mul_of_nonneg_left ht (by positivity : 0 ≤ 1/‖x-y‖^(d-1))).trans ?_
    unfold F
    rw [norm_sub_rev y x,← Real.rpow_natCast,Nat.cast_sub (by omega : 1 ≤ d),Nat.cast_one,
      one_div (‖x-y‖^((d:ℝ)-1)),← Real.rpow_neg hp.le,mul_left_comm,
      ← Real.rpow_add hp,show -((d:ℝ)-1)+1/2 = -((d:ℝ)-1-1/2) by ring]
  have hm : AEStronglyMeasurable (radialCost D v x b) D.surfaceMeasure := by
    have ht : Measurable (fun y => 1/‖x-y‖^(d-1)) := by fun_prop
    exact ht.aestronglyMeasurable.mul ((Lp.aestronglyMeasurable v).sub
      ((normal_bounded D).aestronglyMeasurable.mul aestronglyMeasurable_const)).norm
  have hg := hi.mono' hm he
  refine ⟨b,hg,(integral_mono_ae hg hi (he.mono fun _ h => (le_abs_self _).trans h)).trans ?_⟩
  rw [integral_const_mul]
  exact mul_le_mul_of_nonneg_left (hb x).2 hM

end KS
namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

theorem projected_bounded (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} (ha : a ∈ D.inner) (φ : Data n) :
    MemLp (szegoProjection D (weightLp D ha φ) : W → Ops (n+1)) ⊤ D.surfaceMeasure := by
  have hd : 2 < n+1 := by omega
  let f := continuousTrace D ha
  let g := (asData φ).val
  have hv : (weightLp D ha φ : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure] fun y => f y * g y := by
    filter_upwards [weighted_ae D (szegoTrace D ha).val (asData φ),trace_ae D hd.le ha] with y hy he
    exact hy.trans (congrArg (· * g y) he.symm)
  have hc := trace_continuous D hd.le ha
  have hg := (asData φ).property.continuous.continuousOn (s := D.boundary)
  have hs (x : W) (_ : x ∈ D.boundary) : ContDiffAt ℝ 1 g x :=
    (asData φ).property.contDiffAt.of_le (by simp)
  exact holder_projection D hd _ hv (hc.mul hg) (holder_mul D
    (trace_holder D hd.le (by norm_num) (by norm_num) ha)
    (holder_of_c1 D (by norm_num) (by norm_num) hs) hc hg)

theorem integral_test_iff (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hu : boundaryUnits D ha) :
    (∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure) ↔
      MemLp (Ring.inverse ∘ leftBoundary D ha) 2 D.surfaceMeasure := by
  refine ⟨inverse_l2 D hn hu,fun h φ => ?_⟩
  exact h.mul ((decode n).comp_memLp' (projected_bounded D hn ha φ))

end Para
end Szego.Geometry
