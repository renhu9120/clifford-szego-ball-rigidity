import SzegoDomain.BoundaryFlowField

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

structure Orbit (Ω : SmoothDomain 2) (γ : ℝ → E) : Prop where
  wall : ∀ t, γ t ∈ Ω.boundary
  velocity : ∀ t, HasDerivAt γ (tangent Ω (γ t)) t

theorem orbit_exists (hp : p ∈ Ω.boundary) :
    ∃ γ : ℝ → E, γ 0 = p ∧ Orbit Ω γ := by
  obtain ⟨w,hw⟩ := exists_field Ω
  obtain ⟨K,hK⟩ := hw.lip Ω.isCompact_boundary
  let R (s : ℝ) := |s|+1
  have hr (s) : 0 < R s := by unfold R; positivity
  let I (s : ℝ) := Ioo (-R s) (R s)
  have hi (s) : s ∈ I s := abs_lt.mp (lt_add_one _)
  choose δ hδ hd using fun s => hw.segment p _ (hr s)
  have hwall (s) := hw.wall_segment hp (hr s) (hδ s) (hd s)
  let γ (t : ℝ) := δ t t
  have he (s : ℝ) : EqOn γ (δ s) (I s) := by
    intro t ht
    let m := min (R s) (R t)
    have hh : 0 < m := lt_min (hr s) (hr t)
    have h₁ : Ioo (-m) m ⊆ I t := Ioo_subset_Ioo (neg_le_neg (min_le_right _ _)) (min_le_right _ _)
    have h₂ : Ioo (-m) m ⊆ I s := Ioo_subset_Ioo (neg_le_neg (min_le_left _ _)) (min_le_left _ _)
    exact ODE_solution_unique_of_mem_Ioo (v := fun _ => w) (s := fun _ => Ω.boundary)
      (f := δ t) (g := δ s) (fun _ _ => hK)
      (show (0:ℝ) ∈ Ioo (-m) m from ⟨by linarith,hh⟩)
      (fun _ hy => ⟨hd t _ (h₁ hy),hwall t _ (h₁ hy)⟩)
      (fun _ hy => ⟨hd s _ (h₂ hy),hwall s _ (h₂ hy)⟩)
      ((hδ t).trans (hδ s).symm)
      (abs_lt.mp (lt_min (abs_lt.mpr ht) (abs_lt.mpr (hi t))))
  refine ⟨γ,hδ 0,fun t => hwall t t (hi t),fun t => ?_⟩
  have hh : γ =ᶠ[𝓝 t] δ t :=
    eventually_of_mem (isOpen_Ioo.mem_nhds (hi t)) fun _ hy => he t hy
  rw [hh.hasDerivAt_iff,← hw.wall (hwall t t (hi t))]
  exact hd t t (hi t)

namespace Orbit

lemma continuous (h : Orbit Ω γ) : Continuous γ :=
  continuous_iff_continuousAt.mpr fun t => (h.velocity t).continuousAt

lemma smooth (h : Orbit Ω γ) : ContDiff ℝ ∞ γ := by
  obtain ⟨w,hw⟩ := exists_field Ω
  have he : deriv γ = w ∘ γ :=
    funext fun t => (h.velocity t).deriv.trans (hw.wall (h.wall _)).symm
  rw [contDiff_infty]
  intro n
  induction n with
  | zero => simpa using h.continuous
  | succ n ih =>
    rw [Nat.cast_succ,contDiff_succ_iff_deriv,he]
    exact ⟨fun t => (h.velocity t).differentiableAt,by simp,
      (hw.smooth.of_le (by simp)).comp ih⟩

lemma unique {η : ℝ → E} (h : Orbit Ω γ) (k : Orbit Ω η) (he : γ t = η t) : γ = η := by
  obtain ⟨w,hw⟩ := exists_field Ω
  obtain ⟨K,hK⟩ := hw.lip Ω.isCompact_boundary
  refine ODE_solution_unique_univ (v := fun _ => w) (s := fun _ => Ω.boundary)
    (fun _ => hK) (fun s => ⟨?_,h.wall s⟩) (fun s => ⟨?_,k.wall s⟩) he
  · rw [hw.wall (h.wall s)];exact h.velocity s
  · rw [hw.wall (k.wall s)];exact k.velocity s

lemma translate (h : Orbit Ω γ) (a : ℝ) : Orbit Ω (fun t => γ (t+a)) :=
  ⟨fun _ => h.wall _,fun t => HasDerivAt.comp_add_const t a (h.velocity _)⟩

lemma period_of_eq (h : Orbit Ω γ) {s : ℝ} (he : γ t = γ s) :
    Function.Periodic γ (t-s) := by
  have hh := (h.translate (t-s)).unique (t := s) h (by rw [add_sub_cancel,he])
  exact fun x => congrFun hh x

end Orbit


end Szego.Geometry.Para.Plane.Flow
