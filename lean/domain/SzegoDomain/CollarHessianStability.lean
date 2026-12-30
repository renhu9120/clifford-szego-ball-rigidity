import SzegoDomain.CollarHessianModel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model KS
variable {D : SmoothDomain d}
variable {a x p y : Space d} {F G : Space d → Ops d} {r t : ℝ}

lemma mirror_laplacian (hd : 2 < d) (s : Rolling D.inner D.normal r) (h : Near D a p)
    (hr : ‖a-p‖ < r) :
    lap (axes d) (Ring.inverse ∘ mirror D p ‖a-p‖) a =
      (sphereArea d * (2*‖a-p‖)^(d-3)) • principal d := by
  have h₀ : 0 < d := by omega
  let B := mirror D p ‖a-p‖
  obtain ⟨v,_,he⟩ := mirror_field D h₀ (offset_outside s h.pos hr h.2.1)
  let H := hardyField D (coords d) v
  have heq : B =ᶠ[𝓝 a] H :=
    eventually_of_mem (D.isOpen_inner.mem_nhds h.1) fun _ hx => (he hx).symm
  let T := hardyExtension D h₀ (axes_frame d)
  have hm : solvesLaplace B a :=
    ⟨(T.smooth v a h.1).congr_of_eventuallyEq heq,(lap_congr heq).trans (T.harmonic v a h.1)⟩
  obtain ⟨hv,hj⟩ := scaled_mirror h₀ s h hr
  have hu : IsUnit (B a) := Perturb.scaled_unit (hv.symm ▸ isUnit_one)
  rw [lap_formula hm hu,lap_power hd (show 0 < 2*‖a-p‖ from mul_pos two_pos h.pos) hu,hv,
    funext hj,model_value (by rw [norm_neg,D.norm_normal_of_mem_boundary h.2.1])]

lemma lap_cont {Y : Type} [TopologicalSpace Y] {A : Y → Ops d} {B : Y → Fin d → Ops d}
    {z : Y} (hu : IsUnit (A z)) (ha : ContinuousAt A z)
    (hb : ∀ i, ContinuousAt (fun y => B y i) z) :
    ContinuousAt (fun y => lapValue (A y) (B y)) z := by
  have hi := contDiffAt_ringInverse ℝ (n := 1) hu.unit
  rw [hu.unit_spec] at hi
  have hh : ContinuousAt (fun y => Ring.inverse (A y)) z := hi.continuousAt.comp ha
  have he : ContinuousAt (fun y => defect (A y) (B y)) z :=
    tendsto_finsetSum _ fun i _ => ((hb i).mul hh).mul (hb i)
  exact (continuousAt_const (y := (2:ℝ))).smul ((hh.mul he).mul hh)

theorem lap_stability (d : ℕ) {ε : ℝ} (hε : 0 < ε) :
    ∃ δ > 0, ∀ v : Space d, ‖v‖ = 1 → ∀ (A : Ops d) (B : Fin d → Ops d),
      ‖A - 1‖ < δ → (∀ i, ‖B i - leadingJet v i‖ < δ) →
      ‖lapValue A B - principal d‖ < ε := by
  let A (q : Space d × Errors d) : Ops d := 1 + q.2.1
  let B (q : Space d × Errors d) (i : Fin d) := leadingJet q.1 i + q.2.2 i
  let S := {q : Space d × Errors d | IsUnit (A q) ∧ ‖lapValue (A q) (B q)-principal d‖ < ε}
  have ho : IsOpen S := by
    apply isOpen_iff_mem_nhds.mpr
    intro q hq
    have ha : Continuous A := by unfold A;fun_prop
    have hb (i) : Continuous (fun p => B p i) :=
      (((shape_cont i).comp continuous_fst).mul ((coords d).continuous.comp continuous_fst)).add
        (by fun_prop)
    have hc := lap_cont (A := A) (B := B) hq.1 ha.continuousAt (fun i => (hb i).continuousAt)
    exact (ha.continuousAt.eventually (Units.isOpen.mem_nhds hq.1)).and
      ((hc.sub continuousAt_const).norm.eventually (gt_mem_nhds hq.2))
  have hs : (sphere (0:Space d) 1) ×ˢ ({0} : Set (Errors d)) ⊆ S := by
    rintro ⟨v,w⟩ ⟨hv,hw⟩
    rw [mem_sphere_zero_iff_norm] at hv
    have hz : w = 0 := hw
    subst w
    change IsUnit ((1:Ops d) + 0) ∧
      ‖lapValue ((1:Ops d) + 0) (fun i => leadingJet v i + 0)-principal d‖ < ε
    simpa only [add_zero,model_value hv,sub_self,norm_zero] using
      And.intro (isUnit_one (M := Ops d)) hε
  obtain ⟨U,W,_,hw,hU,hW,h⟩ := generalized_tube_lemma (isCompact_sphere _ _)
    isCompact_singleton ho hs
  obtain ⟨δ,hδ,hb⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨δ,hδ,fun v hv u w hu hh => ?_⟩
  let z : Errors d := (u - 1,fun i => w i - leadingJet v i)
  have hz : z ∈ W := by
    apply hb
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨hu,(pi_norm_lt_iff hδ).mpr hh⟩
  have hx := h (show (v,z) ∈ U ×ˢ W from ⟨hU (mem_sphere_zero_iff_norm.mpr hv),hz⟩)
  have h' := hx.2
  change ‖lapValue (1 + (u-1)) (fun i => leadingJet v i + (w i-leadingJet v i))-principal d‖ < ε
    at h'
  simpa only [add_sub_cancel] using h'


end Szego.Geometry.Pole
