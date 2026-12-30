import SzegoDomain.SkewFlux

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Jump

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {x a : Space d} {u v : OperatorWall D}


variable {z y p : Space d} {r t : ℝ}

def away (p : V) (r : ℝ) := {y | r < ‖y-p‖}

lemma away_meas (p : V) (r : ℝ) : MeasurableSet (away p r) :=
  (isOpen_lt continuous_const (continuous_id.sub continuous_const).norm).measurableSet

def bump (hr : 0 < r) (j : ℕ) : ContDiffBump (0:ℝ) :=
  ⟨r^2,r^2+scaleTime j,by positivity,lt_add_of_pos_right _ (scale_pos _)⟩

def cutoff (hr : 0 < r) (j : ℕ) (t : ℝ) := 1-bump hr j t

lemma cutoff_range (hr : 0 < r) (j : ℕ) (t : ℝ) : cutoff hr j t ∈ Icc (0:ℝ) 1 :=
  ⟨sub_nonneg.mpr (bump hr j).le_one,sub_le_self _ (bump hr j).nonneg⟩

lemma cutoff_zero (hr : 0 < r) (j : ℕ) (ht : |t| ≤ r^2) : cutoff hr j t = 0 := by
  have hh : t ∈ closedBall 0 (bump hr j).rIn := mem_closedBall_zero_iff.mpr ht
  rw [cutoff,(bump hr j).one_of_mem_closedBall hh,sub_self]

lemma cutoff_one (hr : 0 < r) (ht : r^2 < t) : ∀ᶠ j in atTop, cutoff hr j t = 1 := by
  filter_upwards [(tendsto_nhdsWithin_iff.mp scale_limit).1.eventually
    (gt_mem_nhds (sub_pos.mpr ht))] with j hj
  have hh : (bump hr j).rOut ≤ dist t 0 := by
    rw [Real.dist_eq,sub_zero]
    change r^2+scaleTime j ≤ |t|
    linarith [le_abs_self t,show scaleTime j < t-r^2 from hj]
  rw [cutoff,(bump hr j).zero_of_le_dist hh,sub_zero]

def cutoffWeight (d : ℕ) (hr : 0 < r) (j : ℕ) (t : ℝ) :=
  cutoff hr j t * ((Real.sqrt |t|)^d)⁻¹

lemma cutoff_smooth (d : ℕ) (hr : 0 < r) (j : ℕ) : ContDiff ℝ 1 (cutoffWeight d hr j) := by
  rw [contDiff_iff_contDiffAt]
  intro t
  by_cases ht : t = 0
  · subst t
    refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
    filter_upwards [closedBall_mem_nhds (0:ℝ) (by positivity : 0 < r^2)] with u hu
    rw [cutoffWeight,cutoff_zero hr j (mem_closedBall_zero_iff.mp hu),zero_mul]
  have hc : ContDiff ℝ 1 (cutoff hr j) := contDiff_const.sub (bump hr j).contDiff
  have hp := abs_pos.mpr ht
  have ha : ContDiffAt ℝ 1 (fun s : ℝ => |s|) t :=
    contDiffAt_id.norm ℝ ht
  exact hc.contDiffAt.mul (((ha.sqrt hp.ne').pow d).inv (by positivity))

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E]

lemma truncated_integrable (D : SmoothDomain d) (p : V) (hr : 0 < r)
    {f : V → E} (hf : ContinuousOn f (D.boundary \ {p})) :
    Integrable ((away p r).indicator f) D.surfaceMeasure := by
  have he : IsCompact (D.boundary ∩ {y | r ≤ ‖y-p‖}) :=
    D.isCompact_boundary.inter_right (isClosed_le continuous_const
      (continuous_id.sub continuous_const).norm)
  have hh : ContinuousOn f (D.boundary ∩ {y | r ≤ ‖y-p‖}) := by
    refine hf.mono fun y hy => ⟨hy.1,?_⟩
    rintro (rfl : y = p)
    have ht : r ≤ ‖y-y‖ := hy.2
    simp [hr.not_ge] at ht
  have hi := hh.integrableOn_compact (μ := D.surfaceMeasure) he
  rw [integrable_indicator_iff (away_meas _ _)]
  apply hi.mono_set_ae
  filter_upwards [D.ae_mem_boundary] with y hy hu
  exact ⟨hy,(show r < ‖y-p‖ from hu).le⟩


end Szego.Geometry.Jump
