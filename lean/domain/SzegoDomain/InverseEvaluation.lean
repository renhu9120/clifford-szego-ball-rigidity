import SzegoDomain.AffineReduction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma inverse_pair {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] [FiniteDimensional ℝ A]
    {u v : A} (h : u*v=1) : IsUnit u ∧ Ring.inverse u = v := by
  have he := (Units.mk u v h (reverse_inverse h)).isUnit
  exact ⟨he,Ring.inverse_unit (Units.mk u v h (reverse_inverse h))⟩

/-- At wall points where U is a unit we can take the limit of the entire
test polynomial in the unknown trace. No derivatives of the trace occur. -/
theorem inverse_evaluation_ae {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
    [MeasurableSpace E] [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    [FiniteDimensional ℝ A] {Ω : Set E} {μ : Measure E} [IsFiniteMeasure μ]
    {b : Fin d → E} {X : E →L[ℝ] A} {a : E} {k F U : E → A}
    (hd : 2 < d) (ho : IsOpen Ω) (fr : Szego.Frame b X)
    (wall : ∀ᵐ y ∂μ, y ∈ closure Ω) (rep : Reproduces Ω μ a b X k)
    (hf : ∀ x ∈ Ω, DifferentiableAt ℝ F x)
    (hl : ∀ x ∈ Ω, leftD b (X ∘ b) F x = 0)
    (hs : ∀ x ∈ closure Ω, ContDiffAt ℝ 2 U x) (harm : ∀ x ∈ Ω, lap b U x = 0)
    (hi : ∀ x ∈ Ω, U x * F x = 1) (ht : ∀ᵐ x ∂μ, U x * k x = 1) :
    U a = μ.real univ • (1 : A) := by
  let e := Module.finBasis ℝ A
  let l := fun j => (e.coord j).toContinuousLinearMap
  have hr (z : A) : ∑ j, l j z • e j = z := e.sum_repr z
  let g := fun j => probe b X a (fun y => l j (U y))
  have hg (j) (x) (hx : x ∈ closure Ω) : ContDiffAt ℝ 1 (g j) x :=
    probeDiff ((l j).contDiff.contDiffAt.comp x (hs x hx)) a b X
  have H (j) : Integrable (fun x => g j x * k x) μ ∧
      (∫ x, g j x * k x ∂μ) = g j a := by
    refine rep _ (hg j) ?_
    intro x hx
    have h := hs x (subset_closure hx)
    apply probe_monogenic fr ((l j).contDiff.contDiffAt.comp x h)
    change lap b (fun y => l j (U y)) x = 0
    rw [linear_lap (l j) h,harm x hx,map_zero]
  let T := fun x => ∑ j, g j x * Ring.inverse (U x) * e j
  have he (x) (hx : x ∈ Ω) : T x = ((d : ℝ)-2) • (1 : A) := by
    have heq : (fun y => F y * U y) =ᶠ[𝓝 x] fun _ => (1 : A) :=
      eventually_of_mem (ho.mem_nhds hx) fun y hy => reverse_inverse (hi y hy)
    have hz := heq.fderiv_eq (𝕜 := ℝ)
    unfold T g
    rw [(inverse_pair (hi x hx)).2,probe_sum e l hr (hf x hx)
      ((hs x (subset_closure hx)).differentiableAt (by norm_num)) (hl x hx) a]
    simp [integrand,leftD,pd,hz,reverse_inverse (hi x hx)]
  have hzero : (fun x => ∑ j, g j x * k x * e j) =ᶠ[ae μ]
      (fun _ => ((d : ℝ)-2) • (1 : A)) := by
    filter_upwards [wall,ht] with x hx hu
    obtain ⟨hunit,hinv⟩ := inverse_pair hu
    have hunit' := contDiffAt_ringInverse ℝ (n := 1) hunit.unit
    rw [hunit.unit_spec] at hunit'
    have hI : ContDiffAt ℝ 1 (Ring.inverse ∘ U) x :=
      hunit'.comp x ((hs x hx).of_le (by norm_num))
    have hc : ContDiffAt ℝ 1 T x :=
      ContDiffAt.sum (f := fun j t => g j t * Ring.inverse (U t) * e j)
        fun j _ => ((hg j x hx).mul hI).mul contDiffAt_const
    haveI := mem_closure_iff_nhdsWithin_neBot.mp hx
    rw [← hinv]
    exact tendsto_nhds_unique (hc.continuousAt.continuousWithinAt (s := Ω)).tendsto
      (tendsto_const_nhds.congr' (eventually_of_mem self_mem_nhdsWithin fun y hy => (he y hy).symm))
  have step (j) : (∫ x, g j x * k x * e j ∂μ) = g j a * e j :=
    ((ContinuousLinearMap.mul ℝ A).flip (e j) |>.integral_comp_comm (H j).1).trans
      (congrArg (fun z => z * e j) (H j).2)
  have h := integral_congr_ae hzero
  rw [integral_finsetSum _ (fun j _ => (H j).1.mul_const (e j)),integral_const,smul_comm] at h
  have hp : (2:ℝ) < d := by exact_mod_cast hd
  apply (smul_right_inj (M := A) (sub_ne_zero.mpr hp.ne')).mp
  refine Eq.trans ?_ h
  simp only [step,g,probe_at,smul_mul_assoc,one_mul,← Finset.smul_sum,hr]

theorem reduced_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Ops d} (red : Reduced D ha U)
    (hi : ∀ x ∈ D.inner, U x * szegoKernel D ha x = 1) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have hp : 0 < d := by omega
  have he := inverse_evaluation_ae hd D.isOpen_inner (axes_frame d)
    ((smooth_surface D hd.le).support.1.mono fun _ hy => frontier_subset_closure hy)
    (szego_reproduces D hp ha) (fun x hx => (szego_interior D hp ha hx).1.differentiableAt (by simp))
    (fun x hx => (szego_interior D hp ha hx).2) (fun _ _ => red.smooth.contDiffAt)
    red.harmonic hi red.wall
  have eq := hi a ha
  rw [he,smul_mul_assoc,one_mul] at eq
  exact pole_column_ball D hd ha (q := 1) one_ne_zero (by rwa [mul_one])

end Szego.Geometry
