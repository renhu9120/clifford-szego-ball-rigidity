import SzegoDomain.ComplexPlaneProduct

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

open NT
variable {F G A B φ : Space 2 → Cl 1} {s : Side} {r : ℝ}

lemma ZeroFree.cones (h : ZeroFree hp) (hF : HasConeBound Ω r F) (hG : HasConeBound Ω r G) :
    HasConeBound Ω r (fun x => leftInv hp x * F x) ∧
    HasConeBound Ω r (fun x => G x * rightInv hp x) := by
  obtain ⟨C,hC,hb⟩ := h.bounded
  obtain ⟨f,hf,he⟩ := hF
  obtain ⟨g,hg,hi⟩ := hG
  constructor
  · refine ⟨_,hf.const_mul C,?_⟩
    filter_upwards [he] with y hy
    intro x hx
    exact (norm_mul_le _ _).trans (mul_le_mul (hb x (subset_closure hx.1)).1
      (hy x hx) (norm_nonneg _) hC.le)
  · refine ⟨_,hg.const_mul C,?_⟩
    filter_upwards [hi] with y hy
    intro x hx
    simp only [mul_comm C]
    exact (norm_mul_le _ _).trans (mul_le_mul (hy x hx) (hb x (subset_closure hx.1)).2
      (norm_nonneg _) ((norm_nonneg _).trans (hy x hx)))

theorem ZeroFree.dirichlet (h : ZeroFree hp) (u : SquareData Ω) (hr : 1 < r) :
    DirichletSolution Ω r u.val (fixedField (by decide) hp (leftInv hp) (rightInv hp) u) := by
  obtain ⟨h1,h2⟩ := nt_numerators (n := 1) (by decide) hp hr u
  obtain ⟨_,hL,hl⟩ := h1.2.2.1
  obtain ⟨_,hK,hk⟩ := h2.2.2.1
  have hc : Continuous (conjugate (n := 1)) := by
    rw [← barMap_eq];exact (barMap 1).continuous
  refine ⟨fun _ hx => h.sum u hx,maximal_iff.mpr ?_,?_⟩
  · obtain ⟨hu,hv⟩ := h.cones (maximal_iff.mp hL) (maximal_iff.mp hK)
    have ht := hasCone_add hu (hv.map (barMap 1))
    simp only [Function.comp_def,barMap_eq] at ht
    exact ht
  · have hw : ∀ᵐ y ∂Ω.surfaceMeasure, IsUnit (leftBoundary Ω hp y) := by
      filter_upwards [Ω.ae_mem_boundary,closed_trace Ω (by decide) hp] with y hy ht
      rw [← ht]
      exact unit_of_ne (h.1 y (wall_closure _ hy))
    filter_upwards [hl,hk,h.traces.1.limit hr,h.traces.2.limit hr,hw,
      square_decomposition (n := 1) (by decide) hp u] with y h₁ h₂ h₃ h₄ hu hsum
    have ht := (h₃.mul h₁).add ((hc.tendsto _).comp (h₂.mul h₄))
    rw [← hsum hu]
    exact ht

theorem ZeroFree.unique_solution (h : ZeroFree hp) (u : SquareData Ω) (hr : 1 < r)
    (hf : DirichletSolution Ω r u.val F) :
    EqOn F (fixedField (by decide) hp (leftInv hp) (rightInv hp) u) Ω.inner :=
  hf.unique hr (h.dirichlet u hr)

theorem literal_eq (hp : p ∈ Ω.inner) (u : SquareData Ω)
    (hx : x ∈ Ω.inner) (hn : x ≠ p) :
    fixedField (by decide) hp (leftInv hp) (rightInv hp) u x =
      Ring.inverse (kernel Ω hp x) * leftSquare (by decide) hp u x +
      conjugate (rightSquare (by decide) hp u x * Ring.inverse (rightKernel Ω hp x)) := by
  rw [fixedField,direct_left hp hx,direct_right hp hx hn]

theorem at_pole (hp : p ∈ Ω.inner) (u : SquareData Ω) :
    fixedField (by decide) hp (leftInv hp) (rightInv hp) u p =
      Ring.inverse (kernel Ω hp p) * leftSquare (by decide) hp u p := by
  rw [fixedField,direct_left hp hp,rightInv_zero,mul_zero,← barMap_eq,map_zero,add_zero]


end Szego.Geometry.Para.Plane
