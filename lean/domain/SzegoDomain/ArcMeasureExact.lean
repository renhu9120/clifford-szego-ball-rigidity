import SzegoDomain.ArcMeasureAngle

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


open Turning
variable {a : Space 2}

lemma Orbit.shift_inj (h : Orbit Ω γ) (hi : InjOn γ (Ico 0 T)) (b : ℝ) :
    InjOn (fun t => γ (t+b)) (Ico 0 T) := by
  have hle (u v : ℝ) (hu : u ∈ Ico 0 T) (hv : v ∈ Ico 0 T)
      (he : γ (u+b) = γ (v+b)) : u ≤ v := by
    by_contra! hlt
    have hh := h.period_of_eq he 0
    rw [zero_add,add_sub_add_right_eq_sub] at hh
    have hu' : u-v ∈ Ico 0 T := ⟨(sub_pos.mpr hlt).le,by linarith [hu.2,hv.1]⟩
    have hz := hi hu' (show 0 ∈ Ico 0 T from ⟨le_rfl,hv.1.trans_lt hv.2⟩) hh
    linarith
  intro u hu v hv he
  exact le_antisymm (hle _ _ hu hv he) (hle _ _ hv hu he.symm)

lemma Orbit.flux_abs (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner) :
    |ComponentFlux.value Ω (range γ) (γ 0)| = Real.pi := by
  obtain ⟨a,ha⟩ := Ω.exists_neg
  have h₀ : a ∈ Ω.inner := ha
  rw [h.piece.half hc h₀ (mem_range_self 0)]
  rcases h.piece.possible hc h₀ with he | he
  · rw [he,sphere_two,zero_add,mul_div_cancel_left₀ _ (by norm_num),abs_of_pos Real.pi_pos]
  · rw [he,sphere_two,show -(2*Real.pi) + 2*Real.pi/2 = -Real.pi by ring,abs_neg,
      abs_of_pos Real.pi_pos]

theorem Orbit.length (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner) (hT : 0 < T)
    (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    Ω.surfaceMeasure.real (range γ) = T := by
  obtain ⟨a,ha⟩ := Ω.exists_neg
  obtain ⟨x,⟨b,rfl⟩,hm⟩ := h.piece.compact.exists_isMaxOn ⟨_,mem_range_self 0⟩
    (show ContinuousOn (fun x => ‖x-a‖) (range γ) from (continuous_id.sub continuous_const).norm.continuousOn)
  let η := fun t => γ (t+b)
  have k : Orbit Ω η := h.translate b
  have he : range η = range γ := by
    ext y
    constructor
    · rintro ⟨t,rfl⟩
      exact mem_range_self _
    · rintro ⟨t,rfl⟩
      exact ⟨t-b,by rw [show η (t-b) = γ (t-b+b) from rfl,sub_add_cancel]⟩
  have h₁ : Function.Periodic η T := by
    intro t
    unfold η
    rw [add_right_comm,hp]
  have h₂ : InjOn η (Ico 0 T) := h.shift_inj hi b
  have hn : a ≠ η 0 := fun e => ha.ne (e.symm ▸ k.wall 0)
  have h₃ (t) : ‖η t-a‖ ≤ ‖η 0-a‖ := by
    unfold η
    rw [zero_add]
    exact hm (mem_range_self _)
  have hv := k.angle_extreme hT h₁ h₂ hn h₃
  have ht := congrArg abs (k.balance hT h₁ h₂ (fun y => flux Ω.normal (η 0) y 2))
  have hw := k.flux_abs hc
  unfold ComponentFlux.value at hw
  rw [abs_mul,abs_mul,abs_of_nonneg measureReal_nonneg,abs_of_pos hT,hv,hw,he] at ht
  exact mul_right_cancel₀ Real.pi_pos.ne' ht

theorem Orbit.area (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner) (hT : 0 < T)
    (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T)) :
    Measure.map γ (volume.restrict (Ico 0 T)) = Ω.surfaceMeasure.restrict (range γ) := by
  have he := h.proportional hT hp hi
  rw [h.length hc hT hp hi] at he
  ext s
  have hh := congrArg (fun μ : Measure E => μ s) he
  exact (ENNReal.mul_right_inj (ENNReal.ofReal_pos.mpr hT).ne' ENNReal.ofReal_ne_top).mp hh

theorem Orbit.change (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner) (hT : 0 < T)
    (hp : Function.Periodic γ T) (hi : InjOn γ (Ico 0 T))
    {A : Type} [NormedAddCommGroup A] [NormedSpace ℝ A] (f : E → A) :
    (∫ t in (0:ℝ)..T, f (γ t)) = ∫ x in range γ, f x ∂Ω.surfaceMeasure := by
  rw [intervalIntegral.integral_of_le hT.le,← integral_Ico_eq_integral_Ioc,
    ← h.integral_map_Ico hi,h.area hc hT hp hi]


end Szego.Geometry.Para.Plane.Flow
