import SzegoDomain.LevelPassage

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Variation

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


def wallExpression (D : SmoothDomain d) (ha : a ∈ D.inner) (U : V → Ops d) (x : V) :=
  ((d:ℝ)-2) • (closedKernel D ha x * U x) + coords d (x-a) *
    ∑ i, coords d (axes d i) *
      (fderivWithin ℝ (fun y => closedKernel D ha y * U y) (closure D.inner) x (axes d i))

lemma wall_continuous (hd : 2 ≤ d) (ha : a ∈ D.inner)
    {U : V → Ops d} (hs : ContDiffOn ℝ 2 U (closure D.inner)) :
    ContinuousOn (wallExpression D ha U) (closure D.inner) := by
  have hf := (kernel_smooth_on D hd ha).of_le (by simp : (2:ℕ∞ω) ≤ ∞)
  have hu : ContDiffOn ℝ 2 (fun y => closedKernel D ha y * U y) (closure D.inner) := hf.mul hs
  have hv := hu.continuousOn_fderivWithin (unique_closure D) (by norm_num)
  have h1 : ContinuousOn (fun x => ((d:ℝ)-2) • (closedKernel D ha x * U x))
      (closure D.inner) := (continuousOn_const (c := (d:ℝ)-2)).smul hu.continuousOn
  have h2 : ContinuousOn (fun x : V => coords d (x-a)) (closure D.inner) :=
    (coords d).continuous.comp_continuousOn (continuousOn_id.sub (continuousOn_const (c := a)))
  let G := fderivWithin ℝ (fun y => closedKernel D ha y * U y) (closure D.inner)
  have h3 (i : Fin d) : ContinuousOn (fun x => coords d (axes d i) * G x (axes d i))
      (closure D.inner) := (continuousOn_const (c := coords d (axes d i))).mul
      (hv.clm_apply (continuousOn_const (c := axes d i)))
  have h4 := continuousOn_finsetSum
    (f := fun i x => coords d (axes d i) * G x (axes d i)) Finset.univ (fun i _ => h3 i)
  exact h1.add (h2.mul h4)

theorem wall_limit {m : ℕ} (hd : 2 ≤ d) (ha : a ∈ D.inner) (P : ℕ → SmoothDomain d)
    (hP : Exhaustion D a P) {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0))
    (hl : ∀ i, Level D (P i) (τ i)) {U : V → Ops d}
    (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0) (hb : GrowthNear D U m)
    :
    Tendsto (fun i => ∫ y, wallExpression D ha U y ∂(P i).surfaceMeasure)
      atTop (𝓝 (((d:ℝ)-2) • U a)) := by
  let F := szegoKernel D ha
  let T := testValue (axes d) (coords d) a U
  have e (x : V) (hx : x ∈ D.inner) : T x (F x) = wallExpression D ha U x := by
    have h1 := szego_interior D (by omega) ha hx
    have ht : closedKernel D ha =ᶠ[𝓝 x] F :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) (fun _ hy => closed_inner D ha hy)
    have hm : (fun y => closedKernel D ha y * U y) =ᶠ[𝓝 x] fun y => F y * U y :=
      ht.mul EventuallyEq.rfl
    have hN : closure D.inner ∈ 𝓝 x :=
      mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure
    unfold wallExpression
    simp only [fderivWithin_of_mem_nhds hN,hm.fderiv_eq,ht.eq_of_nhds]
    change T x (F x) = ((d:ℝ)-2) • (F x * U x) + coords d (x-a) *
      leftD (axes d) (coords d ∘ axes d) (fun y => F y * U y) x
    unfold T testValue F
    rw [dirac_prod (h1.1.differentiableAt (by simp))
      ((hs x hx).differentiableAt (by norm_num)) h1.2]
  let b := Module.finBasis ℝ (Ops d)
  let l := fun j => (b.coord j).toContinuousLinearMap
  have hr (z : Ops d) : ∑ j, l j z • b j = z := b.sum_repr z
  let g := fun j => probe (axes d) (coords d) a (fun y => l j (U y))
  let I := fun j i => ∫ y, g j y * F y ∂(P i).surfaceMeasure
  have H (j) : (∀ i, Integrable (fun y => g j y * F y) (P i).surfaceMeasure) ∧
      Tendsto (I j) atTop (𝓝 (g j a)) := by
    refine probe_limit hd hP ha ht hl (hb.linear (l j)) ?_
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



end Szego.Geometry.Variation
