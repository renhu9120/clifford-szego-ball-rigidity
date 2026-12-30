import SzegoDomain.Companion

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {A : Type*} [NormedRing A] [NormedAlgebra ℝ A] {X : Space d →L[ℝ] A}

def greenForm (X : V →L[ℝ] A) (g f : V → A) (y : V) : V →L[ℝ] A :=
  ((ContinuousLinearMap.mul ℝ A).flip (f y)).comp (attach X (g y))

lemma green_smooth (X : V →L[ℝ] A) {g f : V → A} {y : V}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f y) :
    ContDiffAt ℝ 1 (greenForm X g f) y :=
  ((ContinuousLinearMap.mul ℝ A).flip.contDiff.contDiffAt.comp y hf).clm_comp
    ((attach X).contDiff.contDiffAt.comp y hg)

lemma green_div (X : V →L[ℝ] A) {g f : V → A} {y : V}
    (hg : ContDiffAt ℝ 1 g y) (hf : ContDiffAt ℝ 1 f y)
    (hr : rightD (axes d) (X ∘ axes d) g y = 0)
    (hl : leftD (axes d) (X ∘ axes d) f y = 0) :
    ballDiv (greenForm X g f) y = 0 := by
  have h (v : V) : fderiv ℝ (greenForm X g f) y v v =
      pd v g y * X v * f y + g y * (X v * pd v f y) := by
    have hv := (ContinuousLinearMap.apply ℝ A v).hasFDerivAt.comp y
      ((green_smooth X hg hf).differentiableAt (by simp)).hasFDerivAt
    have he : fderiv ℝ (greenForm X g f) y v v =
        pd v (fun t => g t * X v * f t) y :=
      (DFunLike.congr_fun hv.fderiv v).symm
    have h1 := hg.differentiableAt (by simp)
    rw [he,pd_mul (h1.mul_const _) (hf.differentiableAt (by simp)),
      pd_mul h1 (differentiableAt_const _),mul_assoc (g y) (X v) _]
    simp [pd]
  have he : ballDiv (greenForm X g f) y =
      rightD (axes d) (X ∘ axes d) g y * f y + g y * leftD (axes d) (X ∘ axes d) f y := by
    simp only [ballDiv,rightD,leftD,axes,EuclideanSpace.basisFun_apply,Function.comp_apply,
      h,Finset.sum_add_distrib,Finset.sum_mul,Finset.mul_sum]
  rw [he,hr,hl,zero_mul,mul_zero,add_zero]

variable [CompleteSpace A]

/-- A continuous density on shrinking spheres tends uniformly to the central value. -/
lemma shrink_spheres (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner)
    {f : V → A} (hf : ContinuousOn f (closure D.inner)) :
    Tendsto (fun r : ℝ => ∫ w : unitSphere d, f (a+r • (w : V)) ∂sphereMeasure d)
      (𝓝[>] 0) (𝓝 (sphereArea d • f a)) := by
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds ha)
  have hnear : ∀ᶠ r in 𝓝[>] (0 : ℝ), ∀ w : unitSphere d, a+r • (w : V) ∈ closure D.inner := by
    filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hr ht
    intro w
    apply subset_closure
    apply hb
    rw [mem_closedBall,dist_eq_norm,add_sub_cancel_left,norm_smul_coe_unitSphere
      (show 0 < r from hr).le]
    exact (show r < δ from ht).le
  obtain ⟨C,hC⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hf
  have hca := hf.continuousAt (mem_of_superset (D.isOpen_inner.mem_nhds ha) subset_closure)
  have eq : sphereArea d • f a = ∫ _w : unitSphere d, f a ∂sphereMeasure d := by rw [integral_const]
  rw [eq]
  refine tendsto_integral_filter_of_dominated_convergence (fun _ => C) ?_ ?_ (integrable_const _) ?_
  · filter_upwards [hnear] with r hr
    have hq : Continuous (fun w : unitSphere d => a+r • (w : V)) := by fun_prop
    have hq' : Continuous (fun w : unitSphere d => f (a+r • (w : V))) := hf.comp_continuous hq hr
    exact hq'.aestronglyMeasurable
  · filter_upwards [hnear] with r hr
    exact Eventually.of_forall fun w => hC _ (hr w)
  · filter_upwards with w
    have ht : Tendsto (fun r : ℝ => a+r • (w : V)) (𝓝[>] 0) (𝓝 a) := by
      have hh : Continuous (fun r : ℝ => a+r • (w : V)) := by fun_prop
      simpa using (hh.continuousWithinAt (x := 0) (s := Set.Ioi 0)).tendsto
    exact hca.tendsto.comp ht


theorem green_limit (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    (X : V →L[ℝ] A) (g f u : V → A) (hu : ContinuousOn u (closure D.inner))
    (hg : ∀ y ∈ closure D.inner, y ≠ a → ContDiffAt ℝ 1 g y)
    (hf : ∀ y ∈ closure D.inner, y ≠ a → ContDiffAt ℝ 1 f y)
    (hr : ∀ y ∈ D.inner, y ≠ a → rightD (axes d) (X ∘ axes d) g y = 0)
    (hl : ∀ y ∈ D.inner, y ≠ a → leftD (axes d) (X ∘ axes d) f y = 0)
    (he : ∀ r : ℝ, 0 < r → ∀ w : unitSphere d,
      r^(d-1) • (g (a+r • (w : V)) * X w * f (a+r • (w : V))) = u (a+r • (w : V))) :
    (∫ y, g y * X (D.normal y) * f y ∂D.surfaceMeasure) = sphereArea d • u a := by
  have lim := shrink_spheres D ha hu
  apply tendsto_nhds_unique _ lim
  obtain ⟨δ,hδ,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds ha)
  apply tendsto_const_nhds.congr'
  filter_upwards [self_mem_nhdsWithin,mem_nhdsWithin_of_mem_nhds (gt_mem_nhds hδ)] with r hp ht
  have hp' : 0 < r := hp
  refine (excisionOn D hd hp' ((closedBall_subset_closedBall (show r < δ from ht).le).trans hb)
    (F := greenForm X g f) (fun y hy hn => green_smooth X (hg y hy hn) (hf y hy hn))
    (fun y hy hn => green_div X (hg y (subset_closure hy) hn) (hf y (subset_closure hy) hn)
      (hr y hy hn) (hl y hy hn))).trans ?_
  exact integral_congr_ae (Eventually.of_forall (he r hp'))

omit [CompleteSpace A] in
lemma unit_cancel (fr : Szego.Frame (axes d) X) (hd : 0 < d) (a : V)
    {r : ℝ} (hr : 0 < r) (w : unitSphere d) :
    r^(d-1) • (cauchy X d a (a + r • (w : V)) * X w) = 1 ∧
    r^(d-1) • (X w * cauchy X d a (a + r • (w : V))) = 1 := by
  have hp : r^(d-1)*r = r^d := by rw [← pow_succ,Nat.sub_add_cancel hd]
  have he : r^(d-1)*((r^d)⁻¹*r) = 1 := by field_simp;linarith
  rw [cauchy,add_sub_cancel_left,norm_smul_coe_unitSphere hr.le,map_smul,smul_mul_assoc,
    smul_mul_assoc,mul_smul_comm,mul_smul_comm,cliff_sq fr,norm_coe_unitSphere,one_pow,one_smul]
  simp only [smul_smul,he,one_smul,and_self]


theorem cauchy_extends_left (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {a : V} (ha : a ∈ D.inner) {f : V → A}
    (hf : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 f y)
    (hl : ∀ y ∈ D.inner, leftD (axes d) (X ∘ axes d) f y = 0) :
    (∫ y, cauchy X d a y * X (D.normal y) * f y ∂D.surfaceMeasure) = sphereArea d • f a := by
  refine green_limit D hd ha X (cauchy X d a) f f
    (fun y hy => (hf y hy).continuousAt.continuousWithinAt)
    (fun _ _ hn => (cauchy_smooth X hn).of_le (by simp)) (fun y hy _ => hf y hy)
    (fun _ _ hn => cauchy_right fr hd hn) (fun y hy _ => hl y hy) ?_
  intro r hr w
  rw [← smul_mul_assoc, (unit_cancel fr hd a hr w).1, one_mul]

theorem cauchy_extends_right (D : SmoothDomain d) (hd : 0 < d) (fr : Szego.Frame (axes d) X)
    {a : V} (ha : a ∈ D.inner) {g : V → A}
    (hg : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 g y)
    (hr : ∀ y ∈ D.inner, rightD (axes d) (X ∘ axes d) g y = 0) :
    (∫ y, g y * (X (D.normal y) * cauchy X d a y) ∂D.surfaceMeasure) = sphereArea d • g a := by
  simp_rw [← mul_assoc]
  refine green_limit D hd ha X g (cauchy X d a) g
    (fun y hy => (hg y hy).continuousAt.continuousWithinAt)
    (fun y hy _ => hg y hy) (fun _ _ hn => (cauchy_smooth X hn).of_le (by simp))
    (fun y hy _ => hr y hy) (fun _ _ hn => cauchy_left fr hd hn) ?_
  intro r hp w
  rw [mul_assoc,← mul_smul_comm, (unit_cancel fr hd a hp w).2, mul_one]

end Szego.Geometry
