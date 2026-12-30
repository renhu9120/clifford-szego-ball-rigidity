import SzegoDomain.TraceProducts

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {a : Space d → ℝ}

def wallPair (D : SmoothDomain d) (F : V → Ops d) (u : WallMap D) :=
  ∫ y, F y * zeroOff D u y ∂D.surfaceMeasure

lemma wallPair_limit (D : SmoothDomain d) {F : V → Ops d} (hf : ContinuousOn F D.boundary)
    {U : ℕ → WallMap D} {u : WallMap D} (hu : Tendsto U atTop (𝓝 u)) :
    Tendsto (fun n => wallPair D F (U n)) atTop (𝓝 (wallPair D F u)) := by
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hf
  have bdd {E : Type} [NormedAddCommGroup E] {g : ℕ → E} {y : E}
      (h : Tendsto g atTop (𝓝 y)) : ∀ᶠ n in atTop, ‖g n‖ < ‖y‖ + 1 :=
    h.norm.eventually (gt_mem_nhds (lt_add_one ‖y‖))
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => |C| * (‖u‖+1))
  · exact Eventually.of_forall fun n => SmoothDomain.aestronglyMeasurable_of_continuousOn
      (hf.mul (zeroOff_cont D _))
  · filter_upwards [bdd (E := WallMap D) (g := U) (y := u) hu] with n hn
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [zeroOff_on _ hy]
    exact (norm_mul_le _ _).trans (mul_le_mul ((hC y hy).trans (le_abs_self _))
      (((U n).norm_coe_le_norm _).trans (le_of_lt hn)) (norm_nonneg _) (abs_nonneg _))
  · exact integrable_const _
  · filter_upwards [D.ae_mem_boundary] with y hy
    simp only [zeroOff_on _ hy]
    exact tendsto_const_nhds.mul (hu.eval tendsto_const_nhds)

lemma wallPair_ambient (D : SmoothDomain d) (F : V → Ops d) (f : Ambient d) :
    wallPair D F (f.wall D) = ∫ y, F y * f.val y ∂D.surfaceMeasure := by
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [zeroOff_on _ hy]
  rfl

lemma test_ibp (h : NormalFactor D a) (u v : WallMap D)
    {f : ℕ → Ambient d} (hu : Tendsto (fun n => (f n).wall D) atTop (𝓝 u))
    (i j : Fin d) (hv : Tendsto (fun n => tanArray h (f n) i j) atTop (𝓝 v))
    {F : V → Ops d} (hf : ContDiff ℝ ∞ F) :
    wallPair D (along (tangent (smoothNormal D a) i j) F) u = -wallPair D F v := by
  let X := tangent (smoothNormal D a) i j
  have hx := tangent_smooth h.smooth i j
  have hl := wallPair_limit D (along_smooth hx hf).continuous.continuousOn hu
  have hr := wallPair_limit D hf.continuous.continuousOn hv
  refine tendsto_nhds_unique hl (hr.neg.congr' (Eventually.of_forall fun n => ?_))
  dsimp only
  rw [tanArray,wallPair_ambient,wallPair_ambient,eq_comm,eq_neg_iff_add_eq_zero]
  rw [← integral_add
    (D.integrable_of_continuousOn ((along_smooth hx hf).mul (f n).reg).continuous.continuousOn)
    (D.integrable_of_continuousOn (hf.mul ((f n).tan h i j).reg).continuous.continuousOn)]
  refine Eq.trans (integral_congr_ae (Eventually.of_forall fun y => ?_))
    (tangent_integral D h.onWall (hf.mul (f n).reg) i j)
  exact (pd_mul (hf.differentiable (by simp) y) ((f n).reg.differentiable (by simp) y)
    (X y)).symm

lemma wall_test_field (D : SmoothDomain d) {x : V} (hx : x ∉ D.boundary) :
    ∃ G : V → Ops d, ContDiff ℝ ∞ G ∧
      ∀ y ∈ D.boundary, G =ᶠ[𝓝 y] cauchy (coords d) d x := by
  obtain ⟨r,hr,hb⟩ := Metric.nhds_basis_closedBall.mem_iff.mp
    (D.isCompact_boundary.isClosed.isOpen_compl.mem_nhds hx)
  let χ : ContDiffBump x := ⟨r/4,r/2,by positivity,by linarith⟩
  let G := fun y => (1-χ y) • cauchy (coords d) d x y
  refine ⟨G,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro y
    by_cases hy : y = x
    · subst y
      refine (contDiffAt_const (c := (0 : Ops d))).congr_of_eventuallyEq ?_
      filter_upwards [closedBall_mem_nhds x χ.rIn_pos] with z hz
      simp [G,χ.one_of_mem_closedBall hz]
    · have hχ : ContDiff ℝ ∞ χ := χ.contDiff
      exact ((contDiffAt_const (c := (1:ℝ))).sub hχ.contDiffAt).smul (cauchy_smooth _ hy)
  · intro y hy
    have ho : r < dist y x := by
      by_contra! hl
      exact hb (mem_closedBall.mpr hl) hy
    filter_upwards [isOpen_lt continuous_const (continuous_id.dist continuous_const)
      |>.mem_nhds (show y ∈ {z | r < dist z x} from ho)] with z hz
    have he : χ z = 0 := χ.zero_of_le_dist (by change r/2 ≤ _;linarith [show r < dist z x from hz])
    simp [G,he]

end KS
end Szego.Geometry
