import SzegoDomain.FundamentalJet

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}

abbrev Errors (d : ℕ) := Ops d × (Fin d → Ops d)

theorem stable_shape (hd : 2 < d) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ v : V, ‖v‖ = 1 → ∀ (A : Ops d) (B : Fin d → Ops d),
      ‖A - coords d v‖ < ε → (∀ i, ‖B i - shape v i‖ < ε) → Obstructed A B := by
  let S : Set (V × Errors d) := {p | Obstructed (coords d p.1 + p.2.1) (fun i => shape p.1 i + p.2.2 i)}
  have ho : IsOpen S := by
    refine isOpen_iff_mem_nhds.mpr (fun p hp => ?_)
    have hA : Continuous (fun p : V × Errors d => coords d p.1 + p.2.1) := by fun_prop
    have hB (i) : Continuous (fun p : V × Errors d => shape p.1 i + p.2.2 i) :=
      ((shape_cont i).comp continuous_fst).add (by fun_prop)
    exact Obstructed.open_at (A := fun q : V × Errors d => coords d q.1 + q.2.1)
      (B := fun q i => shape q.1 i + q.2.2 i) (p := p) hp hA.continuousAt
      (fun i => (hB i).continuousAt)
  have hs : (sphere (0:V) 1) ×ˢ ({0} : Set (Errors d)) ⊆ S := by
    rintro ⟨v,w⟩ ⟨hv,hw⟩
    rw [mem_sphere,dist_zero_right] at hv
    have he : w = 0 := hw
    subst w
    change Obstructed (coords d v + 0) (fun i => shape v i + 0)
    simpa using shape_obstruction hd hv
  obtain ⟨U,W,_,hw,hU,hW,h⟩ := generalized_tube_lemma (isCompact_sphere _ _)
    isCompact_singleton ho hs
  obtain ⟨ε,hε,hb⟩ := Metric.mem_nhds_iff.mp (hw.mem_nhds (hW (mem_singleton _)))
  refine ⟨ε,hε,fun v hv A B ha hB => ?_⟩
  let z : Errors d := (A - coords d v,fun i => B i - shape v i)
  have hz : z ∈ W := by
    apply hb
    rw [mem_ball,dist_zero_right,Prod.norm_def,max_lt_iff]
    exact ⟨ha,(pi_norm_lt_iff hε).mpr hB⟩
  have hh := h (show (v,z) ∈ U ×ˢ W from ⟨hU (by rwa [mem_sphere,dist_zero_right]),hz⟩)
  change Obstructed (coords d v + (A - coords d v))
    (fun i => shape v i + (B i - shape v i)) at hh
  simpa only [add_sub_cancel] using hh

lemma direction_unit {z : V} (hz : z ≠ 0) : ‖‖z‖⁻¹ • z‖ = 1 := by
  rw [norm_smul,Real.norm_of_nonneg (by positivity),inv_mul_cancel₀ (norm_ne_zero_iff.mpr hz)]

lemma cauchy_scaled (hd : 0 < d) (hx : x ≠ a) :
    ‖x-a‖^(d-1) • cauchy (coords d) d a x = coords d (‖x-a‖⁻¹ • (x-a)) := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  rw [cauchy,smul_smul,map_smul]
  congr 1
  rw [show ‖x-a‖^d = ‖x-a‖^(d-1) * ‖x-a‖ by rw [← pow_succ,Nat.sub_add_cancel hd]]
  field_simp

lemma pd_scaled (hd : 0 < d) (hx : x ≠ a) (i : Fin d) :
    ‖x-a‖^d • pd (axes d i) (cauchy (coords d) d a) x =
      shape (‖x-a‖⁻¹ • (x-a)) i := by
  have hp := norm_pos_iff.mpr (sub_ne_zero.mpr hx)
  have hneg (r : ℝ) (z : Ops d) : -(r • z) = (-r) • z := by ext p i; simp
  rw [(cauchy_deriv hd hx _).2,smul_add,smul_smul,mul_inv_cancel₀ (by positivity),one_smul,
    shape,real_inner_smul_left,map_smul,sub_eq_add_neg (coords d (axes d i)),hneg,smul_smul,smul_smul,smul_smul]
  congr 2
  rw [pow_add]
  field_simp

end Szego.Geometry.Pole
