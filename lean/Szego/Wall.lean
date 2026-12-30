import Szego.Flux
import Szego.Hardy

/-! The upper area bound uses a regular monogenic companion of the
Szegő kernel and the weak maximum principle. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable {b : OrthonormalBasis (Fin d) ℝ E} {X : E →L[ℝ] A}
  {Ω : Set E} {a p : E} {F : E → A} {ν : E → E} {σ : ℝ}

/-- In the positive Clifford representation, this is the negative of
the adjoint of the regular Garabedian remainder, scaled by σ. -/
def Companion (Ω : Set E) (a : E) (ν : E → E) (σ : ℝ)
    (b : Fin d → E) (X : E →L[ℝ] A) (F : E → A) : Prop :=
  ∃ V : E → A, ContinuousOn V (closure Ω) ∧
    (∀ y ∈ Ω, ContDiffAt ℝ 2 V y) ∧
    (∀ y ∈ Ω, leftD b (X ∘ b) V y = 0) ∧
    ∀ y ∈ frontier Ω, V y = σ • (X (ν y) * F y) - cauchy X d a y

lemma position_harmonic (X : E →L[ℝ] A) (a : E) (y : E) (b : Fin d → E) :
    lap b (fun z => X (z-a)) y = 0 := by
  have h (i) : pd (b i) (fun z => X (z-a)) = fun _ => X (b i) := by
    funext z
    have he : HasFDerivAt (fun w => X (w-a)) X z := by
      simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
        (X.hasFDerivAt.comp z ((hasFDerivAt_id (𝕜 := ℝ) z).sub_const a))
    exact congrArg (fun L : E →L[ℝ] A => L (b i)) he.fderiv
  unfold lap
  simp_rw [h]
  simp [pd]

lemma radial_product {V : E → A} (fr : Frame b X) (ho : IsOpen Ω)
    (hv : ∀ y ∈ Ω, ContDiffAt ℝ 2 V y)
    (hl : ∀ y ∈ Ω, leftD b (X ∘ b) V y = 0) (a : E) {y : E} (hy : y ∈ Ω) :
    lap b (fun z => X (z-a) * V z) y = 0 := by
  have hx : ContDiffAt ℝ 2 (fun z => X (z-a)) y :=
    X.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)
  have he : HasFDerivAt (fun w => X (w-a)) X y := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using
      (X.hasFDerivAt.comp y ((hasFDerivAt_id (𝕜 := ℝ) y).sub_const a))
  have h (i) : pd (b i) (fun z => X (z-a)) y = X (b i) :=
    congrArg (fun L : E →L[ℝ] A => L (b i)) he.fderiv
  rw [lap_mul hx (hv y hy), position_harmonic X a y b, harmonic_of_left ho fr hl hy (hv y hy)]
  simp_rw [h]
  have h0 : ∑ i, X (b i) * pd (b i) V y = 0 := hl y hy
  simp [h0]

lemma rev_position (P : Pairing X b) (u : E) : P.rev (X u) = X u := by
  rw [← expand_frame b X u, map_sum]
  exact sum_congr rfl fun i _ => by rw [map_smul,P.rev_gen]

/-- Scalarize a right factor q without requiring q to be invertible. -/
theorem column_scalar (fr : Frame b X) (P : Pairing X b) {q : A} (hq : q ≠ 0) :
    ∃ l : A →L[ℝ] ℝ, ∀ u v : E, l (X u * X v * q) = ⟪u,v⟫ := by
  let B := P.rev q * q
  have hB : P.sc B ≠ 0 := fun h => hq (P.definite q h)
  let L := (ContinuousLinearMap.mul ℝ A) (P.rev q)
  let T := ((ContinuousLinearMap.mul ℝ A).flip q).comp P.rev
  refine ⟨(2 * P.sc B)⁻¹ • (P.sc.comp (L + T)), fun u v => ?_⟩
  change (2 * P.sc B)⁻¹ * P.sc
    (P.rev q * (X u * X v * q) + P.rev (X u * X v * q) * q) = _
  have eq : P.rev q * (X u * X v * q) + P.rev (X u * X v * q) * q =
      (2 * ⟪u,v⟫) • B := by
    rw [P.rev_mul,P.rev_mul,rev_position P,rev_position P,
      ← mul_assoc (P.rev q) (X u * X v) q, ← add_mul, ← mul_add,
      cliff_anti fr,mul_smul_comm,mul_one,smul_mul_assoc]
  rw [eq,map_smul,smul_eq_mul]
  field_simp

variable [MeasurableSpace E] {μ : Measure E} {q : A}

theorem upper_area_ge_two (hd : 2 ≤ d)
    (fr : Frame b X) (P : Pairing X b)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (s : Surface Ω μ ν σ d) (comp : Companion Ω a ν σ b X F)
    (hq : q ≠ 0) (col : ∀ x ∈ closure Ω, μ.real Set.univ • (F x * q) = q)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) :
    μ.real Set.univ / ‖p-a‖^(d-2) ≤ σ * ‖p-a‖ := by
  obtain ⟨lq,hsq⟩ := column_scalar fr P hq
  let l := lq.comp ((ContinuousLinearMap.mul ℝ A).flip q)
  have hs (u v) : l (X u * X v) = ⟪u,v⟫ := hsq u v
  obtain ⟨V,hc,hv,hl,hb⟩ := comp
  let M := μ.real Set.univ
  let g := fun z => M * l (X (z-a) * V z)
  let L := M • l
  have hcont : ContinuousOn g (closure Ω) :=
    L.continuous.comp_continuousOn
      ((X.continuous.comp (continuous_id.sub continuous_const)).continuousOn.mul hc)
  have hw (y) (hy : y ∈ Ω) : ContDiffAt ℝ 2 (fun z => X (z-a) * V z) y :=
    (X.contDiff.contDiffAt.comp y (contDiffAt_id.sub contDiffAt_const)).mul (hv y hy)
  have hg (y) (hy : y ∈ Ω) : ContDiffAt ℝ 2 g y :=
    L.contDiff.contDiffAt.comp y (hw y hy)
  have hh (y) (hy : y ∈ Ω) : lap b g y = 0 := by
    change lap b (fun z => L (X (z-a) * V z)) y = _
    rw [linear_lap L (hw y hy), radial_product fr ho hv hl a hy, map_zero]
  have bd (y) (hy : y ∈ frontier Ω) : g y ≤ σ * ‖p-a‖ - M / ‖p-a‖^(d-2) := by
    have hn : 0 < ‖y-a‖ := norm_pos_iff.mpr (sub_ne_zero.mpr
      (show y ≠ a from fun eq => by
        rw [ho.frontier_eq] at hy
        exact hy.2 (eq.symm ▸ ha)))
    have h₁ : l (X (y-a) * (M • V y)) =
        l (X (y-a) * (σ • X (ν y) - M • cauchy X d a y)) := by
      change lq (X (y-a) * (M • V y) * q) = lq (X (y-a) * _ * q)
      rw [mul_assoc, mul_assoc (X (y-a)) _ q, hb y hy, smul_mul_assoc, sub_mul, smul_mul_assoc,
        mul_assoc, smul_sub, smul_comm M σ, ← mul_smul_comm, show M • (F y * q) = q from
          col y (frontier_subset_closure hy), sub_mul, smul_mul_assoc, smul_mul_assoc]
    have hs' : g y = σ * ⟪y-a,ν y⟫ - M / ‖y-a‖^(d-2) := by
      change M • l (X (y-a) * V y) = _
      rw [← map_smul, ← mul_smul_comm, h₁, mul_sub, mul_smul_comm, cauchy,
          mul_smul_comm, mul_smul_comm, map_sub, map_smul, map_smul, map_smul,
          hs, hs, real_inner_self_eq_norm_sq]
      simp only [smul_eq_mul]
      rw [show ‖y-a‖^d = ‖y-a‖^(d-2)*‖y-a‖^2 by rw [← pow_add, Nat.sub_add_cancel hd]]
      field_simp
    rw [hs']
    have hle := hmax y (frontier_subset_closure hy)
    have hdot := (le_abs_self _).trans (abs_real_inner_le_norm (y-a) (ν y))
    rw [s.normal y hy, mul_one] at hdot
    exact sub_le_sub (mul_le_mul_of_nonneg_left (hdot.trans hle) s.sigma_pos.le)
      (div_le_div_of_nonneg_left (measureReal_nonneg) (pow_pos hn _) (pow_le_pow_left₀ hn.le hle _))
  let i : Fin d := ⟨0,by omega⟩
  have hunit : innerSL ℝ (b i) (b i) = 1 := by
    rw [innerSL_apply_apply,real_inner_self_eq_norm_sq,b.orthonormal.1 i,one_pow]
  have h := maximum_le ho hk _ i hunit hcont hg hh _ bd (subset_closure ha)
  have hga : g a = 0 := by simp [g]
  rw [hga] at h
  exact sub_nonneg.mp h

theorem upper_area (hd : 2 < d)
    (fr : Frame b X) (P : Pairing X b)
    (ho : IsOpen Ω) (hk : IsCompact (closure Ω)) (ha : a ∈ Ω)
    (s : Surface Ω μ ν σ d) (comp : Companion Ω a ν σ b X F)
    (hq : q ≠ 0) (col : ∀ x ∈ closure Ω, μ.real Set.univ • (F x * q) = q)
    (hmax : ∀ y ∈ closure Ω, ‖y-a‖ ≤ ‖p-a‖) :
    μ.real Set.univ / ‖p-a‖^(d-2) ≤ σ * ‖p-a‖ :=
  upper_area_ge_two hd.le fr P ho hk ha s comp hq col hmax

end Szego.Geometry
