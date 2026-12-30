import SzegoDomain.BoundaryFlowOrbit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane.Flow
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p x : Space 2} {γ : ℝ → Space 2} {t : ℝ}

namespace Orbit

lemma derivative_one (h : Orbit Ω γ) (t : ℝ) :
    HasStrictDerivAt (parameter Ω (γ t) ∘ γ) 1 t := by
  have ht : HasDerivAt (parameter Ω (γ t) ∘ γ) 1 t := by
    have he := (parameter Ω (γ t)).hasFDerivAt.comp_hasDerivAt t (h.velocity t)
    rwa [parameter,innerSL_apply_apply,real_inner_self_eq_norm_sq,tangent_norm (h.wall t),one_pow] at he
  exact (((parameter Ω (γ t)).contDiff.comp h.smooth).contDiffAt.hasStrictDerivAt ht (by simp))

lemma locally_injective (h : Orbit Ω γ) (t : ℝ) : ∃ U ∈ 𝓝 t, InjOn γ U := by
  let L := parameter Ω (γ t)
  let G := (h.derivative_one t).localInverse _ _ _ one_ne_zero
  have he : {s : ℝ | G (L (γ s)) = s} ∈ 𝓝 t :=
    (h.derivative_one t).eventually_left_inverse one_ne_zero
  refine ⟨_,he,?_⟩
  intro u hu v hv heq
  exact hu.symm.trans ((congrArg (G ∘ L) heq).trans hv)

lemma local_image (h : Orbit Ω γ) (t : ℝ) {U : Set ℝ} (hu : U ∈ 𝓝 t) :
    γ '' U ∈ 𝓝[Ω.boundary] (γ t) := by
  let L := parameter Ω (γ t)
  obtain ⟨S,hS,hinj⟩ := local_parameter (h.wall t)
  have hh : U ∩ γ ⁻¹' S ∈ 𝓝 t := inter_mem hu (h.continuous.continuousAt hS)
  have he : (L ∘ γ) '' (U ∩ γ ⁻¹' S) ∈ 𝓝 (L (γ t)) := by
    rw [← show Filter.map (L ∘ γ) (𝓝 t) = 𝓝 (L (γ t)) from
        (h.derivative_one t).map_nhds_eq one_ne_zero]
    exact image_mem_map hh
  refine mem_nhdsWithin_iff_exists_mem_nhds_inter.mpr ⟨S ∩ L ⁻¹' ((L ∘ γ) '' (U ∩ γ ⁻¹' S)),
    inter_mem hS (L.continuous.continuousAt he),?_⟩
  rintro y ⟨⟨hy,⟨s,⟨hs,hz⟩,heq⟩⟩,hy'⟩
  exact ⟨s,hs,hinj ⟨hz,h.wall s⟩ ⟨hy,hy'⟩ heq⟩

lemma image_open (h : Orbit Ω γ) {U : Set ℝ} (hu : IsOpen U) :
    IsOpen ((Subtype.val : Ω.boundary → E) ⁻¹' (γ '' U)) := by
  apply isOpen_iff_mem_nhds.mpr
  rintro x ⟨t,ht,he⟩
  have hh := h.local_image t (hu.mem_nhds ht)
  rw [he] at hh
  rw [nhds_subtype_eq_comap_nhdsWithin]
  exact preimage_mem_comap hh

lemma range_open (h : Orbit Ω γ) :
    IsOpen ((Subtype.val : Ω.boundary → E) ⁻¹' range γ) := by
  simpa only [image_univ] using h.image_open isOpen_univ

lemma subset_of_meet {η : ℝ → E} (h : Orbit Ω γ) (k : Orbit Ω η)
    (hp : η 0 ∈ range γ) : range η ⊆ range γ := by
  obtain ⟨s,hs⟩ := hp
  have he := (h.translate s).unique (t := 0) k (by simpa using hs)
  rintro y ⟨t,rfl⟩
  exact ⟨t+s,congrFun he t⟩

lemma range_clopen (h : Orbit Ω γ) :
    IsClopen ((Subtype.val : Ω.boundary → E) ⁻¹' range γ) := by
  refine ⟨?_,h.range_open⟩
  rw [← isOpen_compl_iff,isOpen_iff_mem_nhds]
  intro x hx
  obtain ⟨η,he,k⟩ := orbit_exists x.property
  refine mem_of_superset (k.range_open.mem_nhds (x := x) ⟨0,he⟩) ?_
  rintro y ⟨s,hs⟩ ⟨t,ht⟩
  have hh := (h.translate t).unique (t := 0) (k.translate s) (by simpa using ht.trans hs.symm)
  have hu := congrFun hh (-s)
  change γ (-s+t) = η (-s+s) at hu
  rw [neg_add_cancel,he] at hu
  exact hx ⟨_,hu⟩

theorem range_component (h : Orbit Ω γ) (t : ℝ) :
    range γ = connectedComponentIn Ω.boundary (γ t) := by
  refine Subset.antisymm ((isPreconnected_range h.continuous).subset_connectedComponentIn
    (mem_range_self t) (range_subset_iff.mpr h.wall)) ?_
  rw [connectedComponentIn_eq_image (h.wall t)]
  exact image_subset_iff.mpr (h.range_clopen.connectedComponent_subset (show
    (⟨γ t,h.wall t⟩ : Ω.boundary) ∈ (Subtype.val : Ω.boundary → E) ⁻¹' range γ from mem_range_self t))

end Orbit

end Szego.Geometry.Para.Plane.Flow
