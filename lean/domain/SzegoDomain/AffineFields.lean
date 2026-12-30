import SzegoDomain.UnequalAxes

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


/-- The field belongs to the actual Hardy class via a square-integrable
trace, monogenicity, and the nontangential maximal bound. -/
def HardyField (s : Side) (D : SmoothDomain (n+1)) (F : W → Cl n) : Prop :=
  ∃ φ, MemLp φ 2 D.surfaceMeasure ∧ CliffordPair s D F φ

lemma hardy_of_regular (hs : ∀ y ∈ closure D.inner, ContDiffAt ℝ 1 F y)
    (he : ∀ y ∈ D.inner, equation side F y) : HardyField side D F := by
  have hc : ContinuousOn F (closure D.inner) :=
    fun y hy => (hs y hy).continuousAt.continuousWithinAt
  obtain ⟨K,hK⟩ := D.isCompact_closure_inner.exists_bound_of_continuousOn hc
  refine ⟨F,wall_l2 D (hc.mono (wall_closure D)),fun y hy =>
    ⟨hs _ (subset_closure hy),he y hy⟩,2,by norm_num,⟨fun _ => K,memLp_const K,?_⟩,?_⟩
  · exact Eventually.of_forall fun _ y hy => hK y (subset_closure hy.1)
  · filter_upwards [D.ae_mem_boundary] with y hy
    exact (hs _ (wall_closure _ hy)).continuousAt.tendsto.mono_left
      ((cone_inside _ _ _).trans nhdsWithin_le_nhds)

lemma HardyField.smooth (hn : 0 < n) (h : HardyField side D F) (hx : x ∈ D.inner) :
    ContDiffAt ℝ ∞ F x := by
  obtain ⟨φ,hm,hp⟩ := h
  have he : fromLeft side n ∘ (toLeft side n ∘ F) = F :=
    funext fun _ => from_to _ _
  have hh : ContDiffAt ℝ ∞ (toLeft side n ∘ F) x :=
    (hp.analytic (by omega) hm x hx).contDiffAt
  exact he ▸ (fromLeft side n).contDiff.contDiffAt.comp x hh

lemma HardyField.harmonic (hn : 0 < n) (h : HardyField side D F) (hx : x ∈ D.inner) :
    solvesLaplace F x := by
  apply equation_harmonic side ((h.smooth hn hx).of_le (by simp))
  obtain ⟨_,_,hp⟩ := h
  exact eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => (hp.1 _ hy).2

lemma local_smooth (hn : 0 < n) (hs : ∀ y ∈ D.inner, ContDiffAt ℝ 1 F y)
    (he : ∀ y ∈ D.inner, equation side F y) (hx : x ∈ D.inner) : ContDiffAt ℝ ∞ F x := by
  obtain ⟨r,hr,hc⟩ := Metric.nhds_basis_closedBall.mem_iff.mp (D.isOpen_inner.mem_nhds hx)
  let P := Half.roundDomain x r hr
  have hi : P.inner = ball x r := Half.round_inner _ hr
  have hp : closure P.inner ⊆ D.inner := by rw [hi,closure_ball _ hr.ne'];exact hc
  have h : HardyField side P F := hardy_of_regular (fun y hy => hs _ (hp hy))
    (fun y hy => he _ (hp (subset_closure hy)))
  exact h.smooth hn (by rw [hi];exact mem_ball_self hr)

def test (n : ℕ) (i : Fin n) :=
  linearTest (axes (n+1)).toBasis (regPara n) i

lemma test_axis (i : Fin (n+1)) : regPara n (axes (n+1) i) = gen n i := regPara_eq _

lemma test_real : regPara n ((axes (n+1)).toBasis 0) = 1 := by
  rw [OrthonormalBasis.coe_toBasis,test_axis,gen_zero]

lemma gen_expansion : regPara n ∘ (axes (n+1)).toBasis = gen n := by
  rw [OrthonormalBasis.coe_toBasis]
  exact funext test_axis

lemma hardy_test (D : SmoothDomain (n+1)) (i : Fin n) :
    HardyField .left D (test n i) := by
  refine hardy_of_regular (fun _ _ => (test n i).contDiff.contDiffAt) (fun y _ => ?_)
  have h := linearTest_left _ _ (test_real (n := n)) i y
  rw [gen_expansion,OrthonormalBasis.coe_toBasis] at h
  exact h

lemma hardy_one (side : Side) (D : SmoothDomain (n+1)) :
    HardyField side D (fun _ => 1) := by
  refine hardy_of_regular (fun _ _ => contDiffAt_const) (fun _ _ => ?_)
  cases side <;> simp [equation,leftD,rightD,pd]


end Szego.Geometry.Para.Affine
