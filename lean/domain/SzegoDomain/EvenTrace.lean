import SzegoDomain.EvenProjection

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

lemma transpose_one (d : ℕ) : Model.trans d 1 = 1 := by
  apply Model.basis_ext
  intro i j
  rw [trans_entry]
  simp [Model.basis,Pi.single_apply,eq_comm]

theorem even_transpose {u : Ops d} (hu : u ∈ evenAlg d) :
    Model.trans d u ∈ evenAlg d := by
  refine Algebra.adjoin_induction (p := fun w _ => Model.trans d w ∈ evenAlg d)
    ?_ ?_ ?_ ?_ hu
  · rintro _ ⟨x,y,rfl⟩
    rw [transpose_mul,transpose_coord,transpose_coord]
    exact even_product y x
  · intro r
    rw [Algebra.algebraMap_eq_smul_one,map_smul,transpose_one]
    exact (evenAlg d).smul_mem (evenAlg d).one_mem _
  · intro u v _ _ h k
    rw [map_add]
    exact (evenAlg d).add_mem h k
  · intro u v _ _ h k
    rw [transpose_mul]
    exact (evenAlg d).mul_mem k h

def evenRegular (D : SmoothDomain d) : Set (OperatorWall D) :=
  {h | ∃ f : V → Ops d, (∀ y, f y ∈ evenAlg d) ∧
    (∀ y ∈ closure D.inner, ContDiffAt ℝ 1 f y) ∧
    (∀ y ∈ D.inner, leftD (axes d) (coords d ∘ axes d) f y = 0) ∧
    (h : V → Ops d) =ᶠ[ae D.surfaceMeasure] f}

theorem even_trace_iff (D : SmoothDomain d) (hd : 0 < d) (h : OperatorWall D) :
    h ∈ closure (evenRegular D) ↔ h ∈ traceSpace D (coords d) ∧
      ∀ᵐ y ∂D.surfaceMeasure, h y ∈ evenAlg d := by
  constructor
  · intro hh
    have hl : evenRegular D ⊆ (traceSpace D (coords d) : Set (OperatorWall D)) := by
      rintro u ⟨f,_,hf,hm,he⟩
      exact (Submodule.span ℝ (regularTraces D (coords d))).le_topologicalClosure
        (Submodule.subset_span (show u ∈ regularTraces D (coords d) from ⟨f,hf,hm,he⟩))
    refine ⟨closure_minimal hl (closed_traceSpace D _) hh,(evenWall_fixed D h).mp ?_⟩
    have hs : evenRegular D ⊆ {u | evenWall D u = u} := by
      rintro u ⟨f,hf,_,_,he⟩
      apply (evenWall_fixed D u).mpr
      filter_upwards [he] with y hy
      rw [hy]
      exact hf y
    exact closure_minimal hs (isClosed_eq (evenWall D).continuous continuous_id) hh
  · rintro ⟨hh,he⟩
    have hsub : regularTraces D (coords d) ⊆ evenWall D ⁻¹' closure (evenRegular D) := by
      rintro u ⟨f,hf,hm,ht⟩
      refine subset_closure (s := evenRegular D) (a := evenWall D u) ?_
      exact ⟨evenPart d ∘ f,fun y => part_mem _,fun y hy =>
        (evenPart d).contDiff.contDiffAt.comp y (hf y hy),
        fun y hy => part_monogenic hd ((hf y (subset_closure hy)).differentiableAt (by simp))
          (hm y hy),(evenWall_ae D u).trans (ht.fun_comp (evenPart d))⟩
    have hp : evenWall D h ∈ closure (evenRegular D) :=
      closure_minimal hsub (isClosed_closure.preimage (evenWall D).continuous) (regular_dense D hh)
    rwa [(evenWall_fixed D h).mpr he] at hp

theorem even_orthogonal_projection (D : SmoothDomain d) (hd : 0 < d) {f : OperatorWall D}
    (hf : ∀ᵐ y ∂D.surfaceMeasure, f y ∈ evenAlg d) :
    szegoProjection D f ∈ closure (evenRegular D) ∧
    ∀ h ∈ closure (evenRegular D),
      ⟪toHilbert D h, toHilbert D (f - szegoProjection D f)⟫ = 0 := by
  refine ⟨(even_trace_iff D hd _).mpr ⟨szego_mem D f,projected_even D hd hf⟩,?_⟩
  intro h hh
  rw [surface_inner]
  exact szego_orthogonal D f ((even_trace_iff D hd h).mp hh).1

lemma even_integral {D : SmoothDomain d} {f : V → Ops d} (hi : Integrable f D.surfaceMeasure)
    (he : ∀ᵐ y ∂D.surfaceMeasure, f y ∈ evenAlg d) :
    (∫ y, f y ∂D.surfaceMeasure) ∈ evenAlg d := by
  have h := part_mem (∫ y, f y ∂D.surfaceMeasure)
  rw [← (evenPart d).integral_comp_comm hi] at h
  rwa [integral_congr_ae (show (fun y => evenPart d (f y)) =ᶠ[ae D.surfaceMeasure] f from
    he.mono fun _ hy => part_fixed hy)] at h

theorem kernel_even (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    {x : V} (hx : x ∈ D.inner) : szegoKernel D ha x ∈ evenAlg d := by
  rw [szegoKernel,← hardy_reproducing D hx]
  apply even_integral (inner_integrable D _ _)
  filter_upwards [trace_even D hd hx,trace_even D hd ha] with y hy hz
  exact (evenAlg d).mul_mem (even_transpose hy) hz

end Szego.Geometry
