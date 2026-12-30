import SzegoDomain.SimplyConnectedWallLog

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

variable {b : Space 2}

lemma exterior_velocity (h : Orbit Ω γ) (b : E) (t : ℝ) :
    (deriv (path γ) t / (path γ t-point.symm b)).im = -flux Ω.normal b (γ t) 2 := by
  rw [path_deriv h,flux,← point.symm.inner_map_map,Complex.inner,
    map_sub,norm_sub_rev,← point.symm.norm_map (γ t-b),map_sub]
  unfold path
  simp only [Function.comp_apply,Complex.div_im,Complex.normSq_eq_norm_sq,Complex.I_mul_im,
    Complex.I_re,Complex.I_im,Complex.mul_re,Complex.conj_re,Complex.conj_im,Complex.sub_re,Complex.sub_im]
  ring

lemma Orbit.exterior_zero (h : Orbit Ω γ) (hb : b ∉ closure Ω.inner)
    {L : E → ℂ} (hl : ContinuousOn L Ω.inner)
    (he : ∀ y ∈ Ω.inner, Complex.exp (L y) = point.symm y-point.symm b) :
    ComponentFlux.value Ω (range γ) b = 0 := by
  obtain ⟨T,hT,hp,hi⟩ := h.positive_period
  have hi' : InjOn γ (Ico 0 T) := by simpa only [zero_add] using (hi 0).injOn
  obtain ⟨H,hH,hH',h₁⟩ := h.log_on_curve hb hp hl he
  have hn : b ∉ range γ := fun h' => hb (wall_closure Ω (h.piece.sub h'))
  have hc : Continuous (fun s => flux Ω.normal b (γ s) 2) :=
    (h.piece.cont hn).comp_continuous h.continuous (fun t => mem_range_self t)
  have hv := angle_integral hT (g := fun s => path γ s - point.symm b) (w := deriv (path γ))
    (c := fun _ => 1) (h := fun s => -flux Ω.normal b (γ s) 2)
    hH.continuousOn (fun s _ => by rw [one_smul];exact h₁ s) (fun _ _ => differentiableAt_const _)
    (fun t _ => (((path_smooth h).differentiable (by simp) t).hasDerivAt).sub_const _)
    (fun t _ => exterior_velocity h _ t) (hc.intervalIntegrable 0 T).neg
  have hh : H T = H 0 := by simpa only [zero_add] using hH' 0
  rw [intervalIntegral.integral_neg,hh,sub_self,neg_eq_zero] at hv
  have hw := h.balance hT hp hi' (fun y => flux Ω.normal b y 2)
  rw [hv,mul_zero] at hw
  exact (mul_eq_zero.mp hw.symm).resolve_left hT.ne'

lemma near_outer (hp : p ∈ Ω.boundary) {S : Set E} (hs : S ∈ 𝓝 p) :
    ∃ b ∈ S, b ∉ closure Ω.inner := by
  obtain ⟨r,hr⟩ := smooth_rolling Ω
  obtain ⟨δ,hδ,hsub⟩ := Metric.mem_nhds_iff.mp hs
  let t := min r δ / 2
  have ht : 0 < t := half_pos (lt_min hr.pos hδ)
  have h₁ : t < r := by unfold t;linarith [hr.pos,min_le_left r δ]
  have h₂ : t < δ := by unfold t;linarith [min_le_right r δ]
  refine ⟨offset Ω t p,hsub ?_,offset_outside hr ht h₁ hp⟩
  rw [offset,mem_ball,dist_eq_norm,add_sub_cancel_left,norm_smul,
    Ω.norm_normal_of_mem_boundary hp,mul_one,Real.norm_of_nonneg ht.le]
  exact h₂

theorem Orbit.inside_of_zero_outside (h : Orbit Ω γ) (hc : IsPreconnected Ω.inner)
    (ha : a ∈ Ω.inner)
    (hz : ∀ b ∉ closure Ω.inner, ComponentFlux.value Ω (range γ) b = 0) :
    ComponentFlux.value Ω (range γ) a = -sphereArea 2 := by
  let S := Ω.boundary \ range γ
  have hp : γ 0 ∉ S := fun hh => hh.2 (mem_range_self _)
  obtain ⟨b,hb,he⟩ := near_outer (h.wall 0)
    (S := {y | ComponentFlux.value Ω S y = ComponentFlux.value Ω S (γ 0)})
    (h.piece.compl.local_value hp)
  have hw : ComponentFlux.value Ω Ω.boundary b = 0 := by
    rw [whole]
    exact ((smooth_surface Ω (by decide)).outside _ he).2
  rw [← h.piece.add,hz b he,zero_add,show ComponentFlux.value Ω S b = ComponentFlux.value Ω S (γ 0) from hb,
    h.piece.wall_other hc ha (mem_range_self 0)] at hw
  have hi := h.piece.add a
  rwa [hw,add_zero,whole_inside ha] at hi


end Szego.Geometry.Para.Plane.Flow
