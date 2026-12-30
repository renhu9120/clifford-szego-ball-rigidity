import SzegoDomain.ComponentFluxPartition
import SzegoDomain.BoundaryFlowComponents

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS ComponentFlux
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t T : ℝ}
variable {G : ℝ → ℝ}


lemma tangent_KS (Ω : SmoothDomain 2) : tangent Ω = KS.tangent Ω.normal 0 1 := by
  funext p
  have h₁ : (point.symm (Ω.normal p)).re = Ω.normal p 0 := by
    rw [← point_zero,LinearIsometryEquiv.apply_symm_apply]
  have h₂ : (point.symm (Ω.normal p)).im = Ω.normal p 1 := by
    rw [← point_one,LinearIsometryEquiv.apply_symm_apply]
  ext i
  fin_cases i
  · simp [Plane.tangent,KS.tangent,point_zero,h₂,axes,EuclideanSpace.inner_single_left]
  · simp [Plane.tangent,KS.tangent,point_one,h₁,axes,EuclideanSpace.inner_single_left]

lemma Orbit.piece (h : Orbit Ω γ) : Piece Ω (range γ) :=
  piece_of_clopen (range_subset_iff.mpr h.wall) h.range_clopen

lemma Orbit.local_time (h : Orbit Ω γ) (t : ℝ) :
    ∃ L : E → ℝ, ContDiffAt ℝ 2 L (γ t) ∧ ∀ᶠ s in 𝓝 t, L (γ s) = s := by
  let P := parameter Ω (γ t)
  let F := P ∘ γ
  have hh : HasStrictDerivAt F 1 t := h.derivative_one t
  have hd := hh.hasStrictFDerivAt_equiv one_ne_zero
  let A := hd.toOpenPartialHomeomorph F
  have ha : t ∈ A.source := hd.mem_toOpenPartialHomeomorph_source
  have hb : A.symm (A t) = t := A.left_inv ha
  have hc : ContDiffAt ℝ 2 A.symm (A t) := by
    refine A.contDiffAt_symm_deriv (f₀' := 1) one_ne_zero (A.map_source ha) ?_ ?_
    · rw [hb];exact hh.hasDerivAt
    · rw [hb];exact (P.contDiff.comp h.smooth).contDiffAt.of_le (by simp)
  change ContDiffAt ℝ 2 A.symm (P (γ t)) at hc
  refine ⟨A.symm ∘ P,hc.comp (γ t) P.contDiff.contDiffAt,?_⟩
  exact eventually_of_mem (A.open_source.mem_nhds ha) fun _ hs => A.left_inv hs

lemma same_period_values (hT : 0 < T) (hp : Function.Periodic γ T)
    (hi : InjOn γ (Ico 0 T)) (hg : Function.Periodic G T) :
    ∃ f : E → ℝ, ∀ t, f (γ t) = G t := by
  have hu : Function.Periodic (fun s => (γ s,G s)) T :=
    fun s => Prod.ext (hp s) (hg s)
  have hh (s : ℝ) : ∃ r ∈ Ico 0 T, γ s = γ r ∧ G s = G r := by
    obtain ⟨r,hr,h⟩ := hu.exists_mem_Ico hT s 0
    rw [zero_add] at hr
    exact ⟨r,hr,congrArg Prod.fst h,congrArg Prod.snd h⟩
  refine ⟨G ∘ Function.invFun γ,fun t => ?_⟩
  obtain ⟨r,hr,he,h₁⟩ := hh t
  obtain ⟨s,hs,hw,h₂⟩ := hh (Function.invFun γ (γ t))
  rw [show γ (Function.invFun γ (γ t)) = γ t from Function.invFun_eq (mem_range_self t)] at hw
  rw [Function.comp_apply,h₂,hi hs hr (hw.symm.trans he),h₁]

lemma Orbit.local_extension (h : Orbit Ω γ) {f : E → ℝ}
    (hf : ContDiff ℝ 2 (f ∘ γ)) {p : E} (hp : p ∈ range γ) :
    ∃ F : E → ℝ, ContDiffAt ℝ 2 F p ∧ ∀ᶠ y in 𝓝 p, y ∈ range γ → F y = f y := by
  obtain ⟨t,rfl⟩ := hp
  obtain ⟨L,hL,he⟩ := h.local_time t
  refine ⟨(f ∘ γ) ∘ L,hf.contDiffAt.comp _ hL,?_⟩
  have hh := h.local_image t (U := {s | L (γ s) = s}) he
  have he' := mem_nhdsWithin_iff_exists_mem_nhds_inter.mp hh
  obtain ⟨U,hU,hsub⟩ := he'
  filter_upwards [hU] with y hy
  intro hry
  obtain ⟨s,hs,rfl⟩ := hsub ⟨hy,h.piece.sub hry⟩
  rw [Function.comp_apply,show L (γ s) = s from hs,Function.comp_apply]


end Szego.Geometry.Para.Plane.Flow
