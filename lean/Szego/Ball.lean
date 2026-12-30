import Szego.Wall

/-! Ball rigidity from a single constant column, for d ≥ 3. -/
noncomputable section
open Finset MeasureTheory Filter
open scoped Topology RealInnerProductSpace
namespace Szego.Geometry
variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

variable [MeasurableSpace E] [CompleteSpace A]
  {b : OrthonormalBasis (Fin d) ℝ E} {X : E →L[ℝ] A} {F : E → A}
  {Ω : Set E} {μ : Measure E} {ν : E → E} {σ : ℝ} {a : E} {q : A}

/-- The direction q can be singular as a matrix. Only q ≠ 0 is used. -/
theorem column_exterior (hd : 2 < d) (ha : a ∈ Ω)
    (fr : Frame b X) (P : Pairing X b)
    (supp : WallSupport Ω μ) (rep : Reproduces Ω μ a b X F)
    (hq : q ≠ 0) (col : ∀ y ∈ closure Ω, μ.real Set.univ • (F y * q) = q) :
    ExteriorMean Ω μ a d := by
  intro z hz
  obtain ⟨l,h⟩ := column_scalar fr P hq
  let L := l.comp ((ContinuousLinearMap.mul ℝ A (X (a-z))).comp
    ((ContinuousLinearMap.mul ℝ A).flip q))
  have eval (y) : L (cauchy X d z y) = radial a z y d := by
    change l (X (a-z) * (cauchy X d z y * q)) = _
    rw [← mul_assoc,cauchy, mul_smul_comm,smul_mul_assoc,map_smul,h,smul_eq_mul,
      norm_sub_rev y z, radial, ← neg_sub z a, ← neg_sub z y, inner_neg_left, inner_neg_right]
    ring
  have ne (x) (hx : x ∈ closure Ω) : x ≠ z := fun he => hz (he ▸ hx)
  obtain ⟨hi,hm⟩ := rep (cauchy X d z)
    (fun x hx => cauchy_C1 (ne x hx) X)
    (fun x hx => cauchy_right fr (by omega : 0 < d) (ne x (subset_closure hx)))
  have eq : (fun y => radial a z y d) =ᶠ[ae μ]
      fun y => μ.real Set.univ • L (cauchy X d z y * F y) := by
    filter_upwards [supp.1] with y hy
    rw [← eval, ← map_smul]
    change l (X (a-z) * (cauchy X d z y * q)) =
      l (X (a-z) * ((μ.real Set.univ • (cauchy X d z y * F y)) * q))
    rw [smul_mul_assoc, mul_assoc (cauchy X d z y) (F y) q, ← mul_smul_comm,
      col y (frontier_subset_closure hy)]
  rw [integral_congr_ae eq, integral_smul,L.integral_comp_comm hi,hm,eval,radial,
    real_inner_self_eq_norm_sq,smul_eq_mul]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr (ne a (subset_closure ha)).symm)
  rw [show ‖z-a‖^d = ‖z-a‖^(d-2)*‖z-a‖^2 by rw [← pow_add, Nat.sub_add_cancel hd.le]]
  field_simp

variable [OpensMeasurableSpace E] [IsFiniteMeasure μ]

theorem constant_column_ball (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (ha : a ∈ Ω) (fr : Frame b X) (P : Pairing X b)
    (wall : Surface Ω μ ν σ d) (rep : Reproduces Ω μ a b X F)
    (comp : Companion Ω a ν σ b X F) (hq : q ≠ 0)
    (const : ∀ y ∈ closure Ω, F y * q = F a * q) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have hu := rep (fun _ => 1) (fun _ _ => contDiffAt_const)
    (fun _ _ => by simp [rightD, pd])
  simp only [one_mul] at hu
  have he : μ.real Set.univ • (F a * q) = q := by
    have h : (fun _ : E => F a * q) =ᶠ[ae μ] fun y => F y * q :=
      wall.support.1.mono fun y hy => (const y (frontier_subset_closure hy)).symm
    have eq : (∫ y, F y * q ∂μ) = (∫ y, F y ∂μ) * q :=
      ((ContinuousLinearMap.mul ℝ A).flip q).integral_comp_comm hu.1
    have ht := (integral_congr_ae h).trans eq
    rwa [integral_const,hu.2,one_mul] at ht
  have col (y) (hy : y ∈ closure Ω) : μ.real Set.univ • (F y * q) = q := by
    rwa [const y hy]
  have mean := column_exterior hd ha fr P wall.support rep hq col
  let i : Fin d := ⟨0,by omega⟩
  obtain ⟨p,hp,hr,hmax⟩ := farthest ho hk ha (b i) (b.orthonormal.1 i)
  have upper := upper_area hd fr P ho hk ha wall comp hq col hmax
  have mass := newton_boundary hd hr hk ha wall.support hmax mean
    (wall.nonatomic p hp) (wall.weak_singular p hp)
  obtain ⟨hi,hflux⟩ := farthest_flux hd hk wall hp hr hmax mean
  refine ⟨‖p-a‖,hr,ball_of_layer_comparison hd ho ha hr hmax wall.support
    (wall.weak_singular p hp) hi ?_⟩
  rw [hflux,mass]
  linarith

variable [Nontrivial A] [FiniteDimensional ℝ E] [FiniteDimensional ℝ A]

/-- The closed, globally harmonic inverse implication. The surface and
companion hypotheses isolate the boundary analysis. -/
theorem inverse_ball (hd : 2 < d) (ho : IsOpen Ω) (hk : IsCompact (closure Ω))
    (ha : a ∈ Ω) (fr : Frame b X) (P : Pairing X b)
    (wall : Surface Ω μ ν σ d) (rep : Reproduces Ω μ a b X F)
    (comp : Companion Ω a ν σ b X F)
    (hf : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 F x)
    (hF : ∀ x ∈ closure Ω, leftD b (X ∘ b) F x = 0)
    {U : E → A} (hu : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x)
    (harm : ∀ x ∈ Ω, lap b U x = 0) (inv : ∀ x ∈ Ω, F x * U x = 1) :
    ∃ R : ℝ, 0 < R ∧ Ω = Metric.ball a R := by
  have h := closed_constant hd ho hk ha b.toBasis fr P wall.support rep hf hF hu harm inv
  exact constant_column_ball hd ho hk ha fr P wall rep comp one_ne_zero
    fun y hy => by rw [h.1 y hy]

end Szego.Geometry
