import SzegoDomain.TraceTransport

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.NT

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}
variable {F : Space d → Ops d} {h : OperatorWall D}

lemma TracePair.cauchy_limit (hF : TracePair D F h) (hc : ContinuousOn F D.inner)
    {z : V} (hz : z ∉ D.boundary) :
    Tendsto (fun t => rawCauchy (D.parallelDomain t) F z) (𝓝[>] (0:ℝ)) (𝓝 (rawCauchy D h z)) := by
  obtain ⟨J,hj,he⟩ := wall_test_field D hz
  have h0 : (∫ y, J y * normalMatrix D y * h y ∂D.surfaceMeasure) = rawCauchy D h z := by
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    rw [(he y hy).self_of_nhds]
  have ht := hF.green_limit hc hj.continuous
  rw [h0] at ht
  apply ht.congr'
  filter_upwards [parallel_inside D,wall_neighborhood D
    (p := fun y => J y = cauchy (coords d) d z y) he] with t hi hh
  apply integral_congr_ae
  filter_upwards [(D.parallelDomain t).ae_mem_boundary] with y hy
  rw [D.parallelDomain_boundary (lt_of_le_of_lt hi.2.2 (by norm_num))] at hy
  obtain ⟨p,hp,rfl⟩ := hy
  rw [hh p hp]

def HardyPair (D : SmoothDomain d) (F : V → Ops d) (h : OperatorWall D) :=
  TracePair D F h ∧ ∀ y ∈ D.inner, ContDiffAt ℝ 1 F y ∧ leftD (axes d) (coords d ∘ axes d) F y = 0

lemma HardyPair.raw (hF : HardyPair D F h) (hd : 0 < d) {z : V} (hz : z ∈ D.inner) :
    rawCauchy D h z = sphereArea d • F z := by
  have hc : ContinuousOn F D.inner := fun y hy => (hF.2 _ hy).1.continuousAt.continuousWithinAt
  have he := (D.tendsto_parallelDomain_ρ z).eventually (gt_mem_nhds (show D.ρ z < 0 from hz))
  refine tendsto_nhds_unique (hF.1.cauchy_limit hc (z := z) (show D.ρ z < 0 from hz).ne)
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [parallel_inside D,mem_nhdsWithin_of_mem_nhds he] with t ht hh
  exact (cauchy_extends_left (D.parallelDomain t) hd (axes_frame d) (a := z) hh
    (fun _ hy => (hF.2 _ (ht.1 hy)).1)
    (fun _ hy => (hF.2 _ (ht.1 (subset_closure hy))).2)).symm

lemma HardyPair.outside (hF : HardyPair D F h) (hd : 0 < d) :
    VanishesOutside D (normalAction D h) := by
  intro z hz
  have hc : ContinuousOn F D.inner := fun y hy => (hF.2 _ hy).1.continuousAt.continuousWithinAt
  have h0 : (∫ y, cauchy (coords d) d z y * normalAction D h y ∂D.surfaceMeasure) =
      rawCauchy D h z := by
    apply integral_congr_ae
    filter_upwards [normal_ae D h] with y hy
    rw [hy,mul_assoc]
  rw [h0]
  refine tendsto_nhds_unique (hF.1.cauchy_limit hc (z := z) (fun hy => hz (wall_closure D hy)))
    (tendsto_const_nhds.congr' ?_)
  filter_upwards [parallel_inside D] with t ht
  have hn {y} (hy : y ∈ closure (D.parallelDomain t).inner) : y ≠ z :=
    fun e => hz (e ▸ subset_closure (ht.1 hy))
  have he := (regular_green (D.parallelDomain t) (g := cauchy (coords d) d z) (G := F)
    (fun _ hy => cauchy_C1 (hn hy) _) (fun _ hy => (hF.2 _ (ht.1 hy)).1)
    (fun _ hy => cauchy_right (axes_frame d) hd (hn (subset_closure hy)))
    (fun _ hy => (hF.2 _ (ht.1 (subset_closure hy))).2)).2
  unfold rawCauchy
  simp_rw [mul_assoc]
  exact he.symm

theorem HardyPair.recover (hF : HardyPair D F h) (hd : 2 ≤ d) :
    h ∈ traceSpace D (coords d) ∧ EqOn (cauchyExtension D (coords d) h) F D.inner := by
  have hd' : 0 < d := by omega
  have hr := (orthogonal_complement D hd _).mp
    ((exterior_iff D hd _).mp (hF.outside hd'))
  rw [normal_twice] at hr
  refine ⟨hr,fun z hz => ?_⟩
  have he := hF.raw hd' hz
  rw [raw_inside D hd' (h := ⟨h,hr⟩) EventuallyEq.rfl] at he
  exact (smul_right_inj (M := Ops d) (sphereArea_pos hd').ne').mp he

theorem hardy_pair (D : SmoothDomain d) (hd : 0 < d) (h : traceSpace D (coords d)) :
    HardyPair D (hardyField D (coords d) h) h.val := by
  have h2 : (1:ℝ) < 2 := by norm_num
  refine ⟨⟨2,h2,controlled D hd h 2 h2,
    (angular_trace D hd h).mono fun _ hy => hy _ h2⟩,?_⟩
  intro x hx
  have hi := extension_regular D hd (axes_frame d) h.val hx
  exact ⟨hi.1.of_le (by simp),hi.2⟩

theorem trace_iff (D : SmoothDomain d) (hd : 2 ≤ d) (h : OperatorWall D) :
    h ∈ traceSpace D (coords d) ↔ ∃ F, HardyPair D F h :=
  ⟨fun hh => ⟨_,hardy_pair D (by omega) ⟨h,hh⟩⟩,fun ⟨_,hh⟩ => (hh.recover hd).1⟩

end Szego.Geometry.NT
