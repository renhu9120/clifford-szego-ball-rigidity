import SzegoDomain.PolynomialProbe

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

theorem polynomial_pole (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Ops d} {q : Ops d} (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0)
    (hi : ∀ x ∈ D.inner, szegoKernel D ha x * U x = q) (hb : GrowthNear D U m) :
    U a = D.surfaceMeasure.real univ • q := by
  obtain ⟨P,τ,hP,ht,hpos,he⟩ := exhaustion_levels D ha
  have hl (i) : Level D (P i) (τ i) := ⟨hpos i,he i⟩
  have hp : 0 < d := by omega
  let F := szegoKernel D ha
  let T := testValue (axes d) (coords d) a U
  have e (x : V) (hx : x ∈ D.inner) : T x (F x) = ((d:ℝ)-2) • q := by
    have heq : (fun y => F y * U y) =ᶠ[𝓝 x] fun _ => q :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) hi
    have h0 : leftD (axes d) (coords d ∘ axes d) (fun y => F y * U y) x = 0 := by
      unfold leftD pd
      rw [heq.fderiv_eq]
      simp
    have h1 := szego_interior D hp ha hx
    unfold T testValue
    rw [← dirac_prod (h1.1.differentiableAt (by simp))
      ((hs x hx).differentiableAt (by norm_num)) h1.2,h0,mul_zero,add_zero]
    exact congrArg (((d:ℝ)-2) • ·) (hi x hx)
  let b := Module.finBasis ℝ (Ops d)
  let l := fun j => (b.coord j).toContinuousLinearMap
  have hr (z : Ops d) : ∑ j, l j z • b j = z := b.sum_repr z
  let g := fun j => probe (axes d) (coords d) a (fun y => l j (U y))
  let I := fun j i => ∫ y, g j y * F y ∂(P i).surfaceMeasure
  have H (j) : (∀ i, Integrable (fun y => g j y * F y) (P i).surfaceMeasure) ∧
      Tendsto (I j) atTop (𝓝 (g j a)) := by
    refine probe_limit hd.le hP ha ht hl (hb.linear (l j)) ?_
    intro x hx
    refine ⟨(l j).contDiff.contDiffAt.comp x (hs x hx),?_⟩
    rw [linear_lap (l j) (hs x hx),hh x hx,map_zero]
  have hsum : Tendsto (fun i => ∑ j, I j i * b j) atTop (𝓝 (((d:ℝ)-2) • U a)) := by
    have hu : (∑ j, g j a * b j) = ((d:ℝ)-2) • U a := by
      simp only [g,probe_at,smul_mul_assoc,one_mul,← Finset.smul_sum,hr]
    rw [← hu]
    exact tendsto_finsetSum _ (fun j _ => (H j).2.mul tendsto_const_nhds)
  have hconst (i) : ∑ j, I j i * b j =
      (P i).surfaceMeasure.real univ • (((d:ℝ)-2) • q) := by
    have hj (j) : I j i * b j = ∫ y, g j y * F y * b j ∂(P i).surfaceMeasure :=
      ((ContinuousLinearMap.mul ℝ (Ops d)).flip (b j) |>.integral_comp_comm ((H j).1 i)).symm
    simp_rw [hj]
    rw [← integral_finsetSum _ (f := fun j y => g j y * F y * b j)
      (fun j _ => ((H j).1 i).mul_const _),← integral_const (μ := (P i).surfaceMeasure) (((d:ℝ)-2) • q)]
    apply integral_congr_ae
    filter_upwards [(P i).ae_mem_boundary] with y hy
    have hin := hP.inside i (wall_closure _ hy)
    exact (test_expand b l hr ((hs y hin).differentiableAt (by norm_num)) (F y)).symm.trans (e y hin)
  have h0 := tendsto_nhds_unique hsum ((hP.area.smul
    (tendsto_const_nhds (x := ((d:ℝ)-2) • q))).congr' (Eventually.of_forall fun i => (hconst i).symm))
  rw [smul_comm] at h0
  have hd' : (2:ℝ) < d := by exact_mod_cast hd
  exact (smul_right_inj (M := Ops d) (sub_ne_zero.mpr hd'.ne')).mp h0

theorem polynomial_column_ball (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Ops d} {q : Ops d} (hq : q ≠ 0) (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0)
    (hi : ∀ x ∈ D.inner, szegoKernel D ha x * U x = q) (hb : GrowthNear D U m) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  have he := polynomial_pole D hd ha hs hh hi hb
  apply pole_column_ball D hd ha hq
  rw [← mul_smul_comm,← he]
  exact hi a ha

end KS
end Szego.Geometry
