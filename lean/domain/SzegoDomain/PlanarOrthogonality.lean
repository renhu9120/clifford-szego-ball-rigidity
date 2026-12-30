import SzegoDomain.PlanarScalar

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

namespace Plane
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

lemma scalar_field (u : traceSpace Ω (coords 2))
    (he : ∀ᵐ y ∂Ω.surfaceMeasure, scalarPart (u.val y) = u.val y) :
    ∀ y ∈ Ω.inner, scalarPart (hardyField Ω (coords 2) u y) = hardyField Ω (coords 2) u y := by
  let L := scalarPart - ContinuousLinearMap.id ℝ (Ops 2)
  intro y hy
  have h (l : Ops 2 →L[ℝ] ℝ) : l (L (hardyField Ω (coords 2) u y)) ≤ 0 := by
    refine hardy_maximum Ω (by decide) (l.comp L) 0 u ?_ y hy
    filter_upwards [he] with x hx
    have hz : L (u.val x) = 0 := sub_eq_zero.mpr hx
    rw [ContinuousLinearMap.comp_apply,hz,map_zero]
  apply sub_eq_zero.mp
  apply Model.basis_ext
  intro i j
  have h1 := h (entry i j)
  have h2 := h (-(entry i j))
  rw [neg_apply] at h2
  exact le_antisymm h1 (neg_nonpos.mp h2)

lemma scalar_constant (hc : IsPreconnected Ω.inner) (u : traceSpace Ω (coords 2))
    (he : ∀ᵐ y ∂Ω.surfaceMeasure, scalarPart (u.val y) = u.val y) :
    ∃ c : Ops 2, ∀ᵐ y ∂Ω.surfaceMeasure, u.val y = c := by
  let G := hardyField Ω (coords 2) u
  let f := realEntry ∘ G
  have hf (y) (hy : y ∈ Ω.inner) : DifferentiableAt ℝ f y :=
    realEntry.differentiableAt.comp y ((extension_regular Ω (by decide) (axes_frame 2)
      u.val hy).1.differentiableAt (by simp))
  have hz : EqOn (fderiv ℝ f) 0 Ω.inner := by
    intro y hy
    have h₀ : G =ᶠ[𝓝 y] fun z => f z • (1:Ops 2) :=
      eventually_of_mem (Ω.isOpen_inner.mem_nhds hy) fun z hv => (scalar_field u he z hv).symm
    have h (i) : pd (axes 2 i) G y = ⟪gradient f y,axes 2 i⟫ • (1:Ops 2) := by
      rw [inner_gradient_left,pd,h₀.fderiv_eq,((hf y hy).hasFDerivAt.smul_const (1:Ops 2)).fderiv,
        ContinuousLinearMap.smulRight_apply]
    have hl : leftD (axes 2) (coords 2 ∘ axes 2) G y = 0 :=
      hardy_monogenic Ω (by decide) (axes_frame 2) u y hy
    simp only [leftD,Function.comp_apply,h,mul_smul_comm,mul_one,expand_frame] at hl
    have hg : gradient f y = 0 := by
      by_contra hn
      exact (unit_vector hn).ne_zero hl
    ext v : 1
    rw [← inner_gradient_left,hg,inner_zero_left];rfl
  obtain ⟨a,ha⟩ := Ω.exists_neg
  have hg (y) (hy : y ∈ Ω.inner) : G y = G a := by
    have h := Ω.isOpen_inner.is_const_of_fderiv_eq_zero hc
      (fun z hz => (hf z hz).differentiableWithinAt) hz hy (show a ∈ Ω.inner from ha)
    exact (scalar_field u he _ hy).symm.trans ((congrArg (· • (1:Ops 2)) h).trans
      (scalar_field u he _ ha))
  refine ⟨G a,?_⟩
  filter_upwards [Ω.ae_mem_boundary,NT.angular_trace Ω (by decide) u] with y hy hlim
  obtain ⟨r,hr,hn⟩ := cone_nonempty Ω hy
  exact tendsto_nhds_unique (hlim r hr) (tendsto_const_nhds.congr'
    (eventually_of_mem ((cone_inside Ω y r) self_mem_nhdsWithin) fun z hv => (hg z hv).symm))

theorem constant_planar_weight (hc : IsPreconnected Ω.inner) {hp : p ∈ Ω.inner}
    (h : Unweighted Ω hp) :
    ∃ Q : Ops 2, ∀ᵐ y ∂Ω.surfaceMeasure,
      (szegoTrace Ω hp).val y * Model.trans 2 ((szegoTrace Ω hp).val y) = Q := by
  let K := closedKernel Ω hp
  let H := fun y => K y * Model.trans 2 (K y)
  have hk := (closed_continuous Ω (by decide) hp).mono (wall_closure Ω)
  have hi : MemLp H 2 Ω.surfaceMeasure := wall_l2 Ω
    (hk.mul ((Model.trans 2).continuous.comp_continuousOn hk))
  let u := hi.toLp _
  have hv : (u : E → Ops 2) =ᶠ[ae Ω.surfaceMeasure] H := hi.coeFn_toLp
  have hw := weight_identity Ω (by decide) h
  have he : VanishesOutside Ω (normalAction Ω u) := by
    intro z hz
    refine (integral_congr_ae ?_).trans (hw.outside_zero (by decide) hz)
    filter_upwards [Ω.ae_mem_boundary,hv,normal_ae Ω u,closed_ae Ω (by decide) hp] with y hy hu hn hf
    rw [hn,hu,weightedNormal,← hf]
    obtain ⟨c,he⟩ := kernel_scalar hp (wall_closure _ hy)
    unfold H K
    rw [he,smul_mul_assoc,mul_smul_comm,one_mul,mul_one]
  have hh := (orthogonal_complement Ω (by decide) _).mp ((exterior_iff Ω (by decide) _).mp he)
  rw [normal_twice] at hh
  have ht : ∀ᵐ y ∂Ω.surfaceMeasure, scalarPart (u y) = u y := by
    filter_upwards [Ω.ae_mem_boundary,hv] with y hy hu
    obtain ⟨c,he⟩ := kernel_scalar hp (wall_closure _ hy)
    rw [hu]
    unfold H K
    rw [he,scalar_fixed]
  obtain ⟨Q,hQ⟩ := scalar_constant hc ⟨u,hh⟩ ht
  refine ⟨Q,?_⟩
  filter_upwards [closed_ae Ω (by decide) hp,hv,hQ] with y hy hv he
  rw [← hy]
  exact hv.symm.trans he

theorem unweighted_disc (hc : IsPreconnected Ω.inner) (hp : p ∈ Ω.inner) :
    Unweighted Ω hp ↔ ∃ R : ℝ, 0 < R ∧ Ω.inner = ball p R := by
  constructor
  · intro h
    obtain ⟨Q,hQ⟩ := constant_planar_weight hc h
    exact constant_norm_ball_ge_two Ω (by decide) hp (Model.tr 2 Q)
      (hQ.mono fun _ hy => congrArg (Model.tr _) hy)
  · rintro ⟨R,hr,he⟩
    exact centre_unweighted Ω (by decide) hp hr he

end Plane
end Para
end Szego.Geometry
