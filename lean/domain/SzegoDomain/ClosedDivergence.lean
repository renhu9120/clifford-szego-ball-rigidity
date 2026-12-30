import SzegoDomain.PlanarFixed

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

def diff (D : SmoothDomain 2) (f : V → ℝ) := fderivWithin ℝ f (closure D.inner)
def outward (D : SmoothDomain 2) (f : V → ℝ) (x : V) := diff D f x (D.normal x)

def div (D : SmoothDomain 2) (J : V → V →L[ℝ] ℝ) (x : V) :=
  ∑ i, fderivWithin ℝ J (closure D.inner) x (axes 2 i) (axes 2 i)
def Δ (D : SmoothDomain 2) (f : V → ℝ) := div D (diff D f)

variable {J : Space 2 → Space 2 →L[ℝ] ℝ}

lemma div_inner (hx : x ∈ D.inner) : div D J x = ballDiv J x := by
  have hh : closure D.inner ∈ 𝓝 x := mem_of_superset (D.isOpen_inner.mem_nhds hx) subset_closure
  simp only [div,ballDiv,fderivWithin_of_mem_nhds hh,axes,EuclideanSpace.basisFun_apply]

lemma div_cont (hj : ContDiffOn ℝ 1 J (closure D.inner)) :
    ContinuousOn (div D J) (closure D.inner) := by
  have hc := hj.continuousOn_fderivWithin (unique_closure D) le_rfl
  exact continuousOn_finsetSum _ fun i _ =>
    (hc.clm_apply (continuousOn_const (c := axes 2 i))).clm_apply (continuousOn_const (c := axes 2 i))

lemma diff_reg (hf : ContDiffOn ℝ 2 f (closure D.inner)) :
    ContDiffOn ℝ 1 (diff D f) (closure D.inner) := hf.fderivWithin (unique_closure D) (by norm_num)

lemma lap_cont (hf : ContDiffOn ℝ 2 f (closure D.inner)) :
    ContinuousOn (Δ D f) (closure D.inner) := div_cont (diff_reg hf)

lemma outward_cont (hf : ContDiffOn ℝ 2 f (closure D.inner)) :
    ContinuousOn (outward D f) D.boundary :=
  ((diff_reg hf).continuousOn.mono (wall_closure D)).clm_apply
    (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)

theorem closed_div (hj : ContDiffOn ℝ 1 J (closure D.inner)) :
    (∫ y in D.inner, div D J y) = ∫ y, J y (D.normal y) ∂D.surfaceMeasure := by
  obtain ⟨a,ha⟩ := D.exists_neg
  obtain ⟨Q,τ,hQ,ht,hp,he⟩ := exhaustion_levels D (a := a) ha
  have hl (i) : Level D (Q i) (τ i) := ⟨hp i,he i⟩
  obtain ⟨s⟩ := has_collar D
  let η := smoothNormal D s.a
  have hc : ContinuousOn (fun y => J y (η y)) (closure D.inner) :=
    hj.continuousOn.clm_apply s.factor.smooth.continuous.continuousOn
  have hw := Variation.boundary_limit hQ ht hl hc
  have hi : IntegrableOn (div D J) (⋃ i, (Q i).inner) := by
    rw [hQ.cover]
    exact inner_integrable_cont D (div_cont hj)
  have h := tendsto_setIntegral_of_monotone (fun i => (Q i).isOpen_inner.measurableSet) hQ.mono hi
  rw [hQ.cover] at h
  have hb : (∫ y, J y (η y) ∂D.surfaceMeasure) = ∫ y, J y (D.normal y) ∂D.surfaceMeasure :=
    integral_congr_ae (D.ae_mem_boundary.mono fun y hy => congrArg (J y) (s.factor.onWall hy))
  refine Eq.trans (tendsto_nhds_unique ?_ hw) hb
  apply h.congr'
  filter_upwards [ht.eventually (gt_mem_nhds s.pos)] with i hi
  have hu (y) (hy : y ∈ closure (Q i).inner) : ContDiffAt ℝ 1 J y :=
    hj.contDiffAt (mem_of_superset (D.isOpen_inner.mem_nhds (hQ.inside i hy)) subset_closure)
  rw [setIntegral_congr_fun (Q i).isOpen_inner.measurableSet (show EqOn (div D J) (ballDiv J)
    (Q i).inner from fun _ hy => div_inner (hQ.inside i (subset_closure hy))),domain_divergence _ hu]
  apply integral_congr_ae
  filter_upwards [(Q i).ae_mem_boundary] with y hy
  rw [hQ.normal i]
  exact congrArg (J y) (s.normal (by rw [(hl i).wall hy,abs_neg,abs_of_pos (hl i).pos];exact le_of_lt hi)).symm

theorem gauss (hf : ContDiffOn ℝ 2 f (closure D.inner)) :
    (∫ y in D.inner, Δ D f y) = ∫ y, outward D f y ∂D.surfaceMeasure :=
  closed_div (diff_reg hf)


end Szego.Geometry.Counting
