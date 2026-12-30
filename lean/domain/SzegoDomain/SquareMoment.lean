import SzegoDomain.SurfaceMoments

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Low
open KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

lemma moment_limit (hd : 2 < d) (ha : a ∈ D.inner) (P : ℕ → SmoothDomain d)
    (hP : Exhaustion D a P) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ i, Level D (P i) (τ i)) {U : V → Ops d}
    (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0) (hb : GrowthNear D U m)
    (hi : ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d)
      (fun y => szegoKernel D ha y * U y) x = 0) :
    Tendsto (fun i => ∫ y, ((d:ℝ)-2) • (szegoKernel D ha y * U y) ∂(P i).surfaceMeasure)
      atTop (𝓝 (((d:ℝ)-2) • U a)) := by
  let F := szegoKernel D ha
  let T := testValue (axes d) (coords d) a U
  have e (x : V) (hx : x ∈ D.inner) : T x (F x) = ((d:ℝ)-2) • (F x * U x) := by
    have h1 := szego_interior D (by omega) ha hx
    unfold T testValue F
    rw [← dirac_prod (h1.1.differentiableAt (by simp))
      ((hs x hx).differentiableAt (by norm_num)) h1.2,hi x hx,mul_zero,add_zero]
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
  apply hsum.congr'
  filter_upwards with i
  have hj (j) : I j i * b j = ∫ y, g j y * F y * b j ∂(P i).surfaceMeasure :=
    ((ContinuousLinearMap.mul ℝ (Ops d)).flip (b j) |>.integral_comp_comm ((H j).1 i)).symm
  simp_rw [hj]
  rw [← integral_finsetSum _ (f := fun j y => g j y * F y * b j)
    (fun j _ => ((H j).1 i).mul_const _)]
  apply integral_congr_ae
  filter_upwards [(P i).ae_mem_boundary] with y hy
  have hin := hP.inside i (wall_closure _ hy)
  exact (test_expand b l hr ((hs y hin).differentiableAt (by norm_num)) (F y)).symm.trans (e y hin)

lemma kernel_product (D : SmoothDomain d) (hd : 0 < d) (ha : a ∈ D.inner) (q : Ops d)
    {x : V} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => szegoKernel D ha y * q) x := by
  let L := (ContinuousLinearMap.mul ℝ (Ops d)).flip q
  have hs := (szego_interior D hd ha hx).1.of_le (show (2:ℕ∞ω) ≤ ∞ by simp)
  exact Para.solves_map L (f := szegoKernel D ha)
    ⟨hs,harmonic_of_left D.isOpen_inner (axes_frame d)
      (fun _ hy => (szego_interior D hd ha hy).2) hx hs⟩

theorem square_moment (hd : 2 < d) (ha : a ∈ D.inner) (q : Ops d)
    (hi : ∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d)
      (fun y => szegoKernel D ha y * (szegoKernel D ha y * q)) x = 0)
    (L : Ops d →L[ℝ] ℝ) :
    (∫ y, L (closedKernel D ha y * (closedKernel D ha y * q)) ∂D.surfaceMeasure) =
      L (szegoKernel D ha a * q) := by
  let U := fun y => szegoKernel D ha y * q
  let K := closedKernel D ha
  let H := fun u : Ops d => L (u * (u*q))
  have hs : ContDiff ℝ 1 H := L.contDiff.comp
    (contDiff_id.mul (contDiff_id.mul (contDiff_const (c := q))))
  have hc := closed_continuous D hd.le ha
  obtain ⟨P,τ,hP,ht,hpos,he⟩ := exhaustion_levels D ha
  have hl (i) : Level D (P i) (τ i) := ⟨hpos i,he i⟩
  have hh := level_test hP ht hl (hs.continuous.comp_continuousOn hc) (test_composition hd.le ha hs)
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn
    (hc.mul (continuousOn_const (c := q)))
  have hb : GrowthNear D U 0 := by
    refine ⟨1,|C|+1,one_pos,by positivity,fun x p hx _ => ?_⟩
    rw [pow_zero,one_mul,show U x = closedKernel D ha x*q from
      congrArg (· * q) (closed_inner D ha hx.1).symm]
    exact (hC x (subset_closure hx.1)).trans ((le_abs_self _).trans (lt_add_one _).le)
  have hu (x) (hx : x ∈ D.inner) := kernel_product D (by omega) ha q hx
  have ht' := moment_limit hd ha P hP ht hl (U := U) (fun _ hx => (hu _ hx).1)
    (fun _ hx => (hu _ hx).2) hb hi
  have he := (L.continuous.tendsto _).comp ht'
  let c := (d:ℝ)-2
  have eq (i : ℕ) :
      L (∫ y, c • (szegoKernel D ha y * U y) ∂(P i).surfaceMeasure) =
        c*(∫ y, H (K y) ∂(P i).surfaceMeasure) := by
    have hsub : (P i).boundary ⊆ closure D.inner :=
      ((wall_closure _).trans (hP.inside i)).trans subset_closure
    have hm : Integrable (fun y => K y*(K y*q)) (P i).surfaceMeasure :=
      (P i).integrable_of_continuousOn ((hc.mul (hc.mul continuousOn_const)).mono hsub)
    rw [integral_smul,map_smul,smul_eq_mul,show
      (∫ y, H (K y) ∂(P i).surfaceMeasure) = _ from L.integral_comp_comm hm]
    congr 2
    apply integral_congr_ae
    filter_upwards [(P i).ae_mem_boundary] with y hy
    unfold K U
    rw [closed_inner D ha (hP.inside i (wall_closure _ hy))]
  have h0 := tendsto_nhds_unique (he.congr' (Eventually.of_forall eq)) (hh.const_mul c)
  rw [map_smul,smul_eq_mul] at h0
  exact (mul_left_cancel₀ (show c ≠ 0 from sub_ne_zero.mpr
    (by exact_mod_cast hd.ne' : (d:ℝ) ≠ 2)) h0).symm

end Low
end Szego.Geometry
