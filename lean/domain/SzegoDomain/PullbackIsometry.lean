import SzegoDomain.MappedArea

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

def pull (q : Weights C) (side : Side) : (W → Cl n) → W → Cl n :=
  match side with
  | .left => leftPull q
  | .right => rightPull q

lemma Chart.area_ac (C : Chart D P) : D.surfaceMeasure ≪ C.area :=
  withDensity_absolutelyContinuous' C.density_meas.aemeasurable (C.density_ae.mono fun _ h => h.2)

lemma Weights.ae (q : Weights C) {p : W → Prop} (h : ∀ᵐ x ∂P.surfaceMeasure, p x) :
    ∀ᵐ y ∂D.surfaceMeasure, p (C.T y) :=
  (ae_of_ae_map C.T_meas (show ∀ᵐ x ∂Measure.map C.T C.area, p x by
    rw [Chart.mapped_area q]; exact h)).filter_mono C.area_ac.ae_le

lemma Weights.change (q : Weights C) {g : W → ℝ} (hg : Integrable g P.surfaceMeasure) :
    (∫ y, C.scale y^n * g (C.T y) ∂D.surfaceMeasure) = ∫ x, g x ∂P.surfaceMeasure := by
  have hm : Integrable g (Measure.map C.T C.area) := by rw [Chart.mapped_area q];exact hg
  refine Eq.trans ?_ (show (∫ x, g x ∂Measure.map C.T C.area) = _ from
    congrArg (fun μ => ∫ x, g x ∂μ) (Chart.mapped_area q))
  rw [integral_map C.T_meas hm.aestronglyMeasurable,Chart.area,
    integral_withDensity_eq_integral_toReal_smul C.density_meas
      (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)]
  apply integral_congr_ae
  filter_upwards [C.density_ae] with y hy
  rw [hy.1,smul_eq_mul]

lemma Weights.comp_square {E : Type} [NormedAddCommGroup E] (q : Weights C) {g : W → E}
    (hg : MemLp g 2 P.surfaceMeasure) : MemLp (g ∘ C.T) 2 D.surfaceMeasure := by
  have h : MemLp g 2 (Measure.map C.T C.area) := by rw [Chart.mapped_area q];exact hg
  have hm := (h.aestronglyMeasurable.comp_aemeasurable C.T_meas).mono_ac C.area_ac
  rw [memLp_two_iff_integrable_sq_norm hm]
  have hi := (memLp_two_iff_integrable_sq_norm h.aestronglyMeasurable).mp h
  have hh := (integrable_map_measure hi.aestronglyMeasurable C.T_meas).mp hi
  have hu := (integrable_withDensity_iff C.density_meas
    (μ := D.surfaceMeasure) (Eventually.of_forall fun _ => ENNReal.ofReal_lt_top)).mp hh
  obtain ⟨z,hz,hz'⟩ := D.isCompact_boundary.exists_isMinOn (D.boundary_nonempty (Nat.succ_pos _))
    C.weight_cont
  have hp := pow_pos (C.pos _ (wall_closure D hz)) n
  refine (hu.const_mul (C.scale z^n)⁻¹).mono' (hm.norm.aemeasurable.pow_const 2).aestronglyMeasurable ?_
  filter_upwards [C.density_ae,D.ae_mem_boundary] with x hx hy
  simp only [Real.norm_of_nonneg (sq_nonneg _),Function.comp_apply,hx.1]
  rw [le_inv_mul_iff₀ hp,mul_comm (C.scale z^n)]
  exact mul_le_mul_of_nonneg_left (hz' hy) (sq_nonneg _)

lemma wall_top {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] {g : W → E}
    (hg : ∀ x ∈ closure D.inner, ContDiffAt ℝ 1 g x) : MemLp g ⊤ D.surfaceMeasure := by
  have hc : ContinuousOn g D.boundary :=
    fun _ hy => (hg _ (wall_closure D hy)).continuousAt.continuousWithinAt
  obtain ⟨A,ha⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  exact memLp_top_of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hc) A
    (D.ae_mem_boundary.mono ha)

lemma Weights.square (q : Weights C) (side : Side) (hf : MemLp f 2 P.surfaceMeasure) :
    MemLp (pull q side f) 2 D.surfaceMeasure := by
  cases side with
  | left => exact (wall_top q.regB).fun_mul (q.comp_square hf)
  | right => exact (q.comp_square hf).fun_mul (wall_top q.regA)

lemma pair_left {u : Cl n} {s : ℝ} (hu : barMap n u*u = s • (1:Cl n)) (x y : Cl n) :
    coefficientPair (u*x) (u*y) = s*coefficientPair x y := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(n+1) ≠ 0)
  rw [mul_left_comm _ s,← trace_pair,← trace_pair,map_mul (represent n),map_mul (represent n),transpose_mul]
  have h : Model.trans (n+1) (represent n u) * represent n u = s • (1:Ops (n+1)) := by
    rw [← represent_conjugate,← map_mul,← barMap_eq,hu,map_smul,map_one]
  rw [mul_assoc,← mul_assoc _ (represent n u),h,smul_mul_assoc,one_mul,mul_smul_comm,
    map_smul,smul_eq_mul]

lemma pair_right {u : Cl n} {s : ℝ} (hu : u*barMap n u = s • (1:Cl n)) (x y : Cl n) :
    coefficientPair (x*u) (y*u) = s*coefficientPair x y := by
  apply mul_left_cancel₀ (by positivity : (2:ℝ)^(n+1) ≠ 0)
  rw [mul_left_comm _ s,← trace_pair,← trace_pair,map_mul (represent n),map_mul (represent n),transpose_mul]
  have h : represent n u * Model.trans (n+1) (represent n u) = s • (1:Ops (n+1)) := by
    rw [← represent_conjugate,← map_mul,← barMap_eq,hu,map_smul,map_one]
  rw [← mul_assoc,trace_cycle,← mul_assoc,← mul_assoc,h,smul_mul_assoc,one_mul,smul_mul_assoc,
    map_smul,smul_eq_mul]

theorem Weights.isometry (q : Weights C) (side : Side) {g : W → Cl n}
    (hf : MemLp f 2 P.surfaceMeasure) (hg : MemLp g 2 P.surfaceMeasure) :
    (∫ y, coefficientPair (pull q side f y) (pull q side g y) ∂D.surfaceMeasure) =
      ∫ x, coefficientPair (f x) (g x) ∂P.surfaceMeasure := by
  refine Eq.trans (integral_congr_ae ?_) (q.change (pair_integrable P hf hg))
  filter_upwards [D.ae_mem_boundary] with y hy
  have hx := wall_closure D hy
  have ht := (pow_pos (C.pos _ hx) n).ne'
  cases side with
  | left => exact pair_left (weight_switch ht (q.normB y hx)) _ _
  | right => exact pair_right (weight_switch ht (q.normA y hx)) _ _

end Covariance
end Para
end Szego.Geometry
