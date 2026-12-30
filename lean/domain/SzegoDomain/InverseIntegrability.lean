import SzegoDomain.DivisionTests

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
open KS

/-- The hard implication in the first boundary term integrability test.
The smooth datum depends on the patch. No inverse is used as a test. -/
theorem matrix_inverse_l2 (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hu : boundaryUnits D ha)
    (ht : ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure) :
    MemLp (fun y => Ring.inverse ((szegoTrace D ha).val y)) 2 D.surfaceMeasure := by
  let k := (szegoTrace D ha).val
  have hk : ∀ᵐ y ∂D.surfaceMeasure, IsUnit (k y) := boundary_matrix_units D hu
  have h (p : D.boundary) := local_identity D (by omega : 2 < n+1) k hk p.property
    (by norm_num : (0:ℝ)<1/2)
  choose r hr φ hφ using show ∀ p : D.boundary, ∃ r : ℝ, ∃ _ : 0 < r,
      ∃ φ : SmoothData (n+1), ∀ᵐ x ∂D.surfaceMeasure, x ∈ ball (p:W) r →
        ‖szegoProjection D (weighted D k φ) x - 1‖ ≤ 1/2 from
    fun p => by obtain ⟨r,hr,φ,e⟩ := h p; exact ⟨r,hr,φ,e⟩
  let U := fun p : D.boundary => ball (p : W) (r p)
  have cover : D.boundary ⊆ ⋃ p, U p := by
    intro x hx
    exact mem_iUnion.mpr ⟨⟨x,hx⟩,mem_ball_self (hr _)⟩
  obtain ⟨s,hs⟩ := D.isCompact_boundary.elim_finite_subcover U (fun _ => isOpen_ball) cover
  let g := fun p : D.boundary => firstBoundaryTerm D ha (weighted D k (φ p))
  have hg (p) : MemLp (g p) 2 D.surfaceMeasure := matrix_test_l2 D hu ht (φ p)
  have hb : MemLp (fun x => ∑ p ∈ s, 2*‖g p x‖) 2 D.surfaceMeasure :=
    memLp_finsetSum s (fun p _ => (hg p).norm.const_mul 2)
  refine hb.mono' (inverse_meas D k hk) ?_
  have hm : ∀ᵐ x ∂D.surfaceMeasure, ∀ p ∈ s, x ∈ U p →
      ‖szegoProjection D (weighted D k (φ p)) x - 1‖ ≤ 1/2 :=
    s.eventually_all.mpr (fun p _ => hφ p)
  filter_upwards [hm,D.ae_mem_boundary] with y hy hY
  obtain ⟨p,hp,he⟩ := mem_iUnion₂.mp (hs hY)
  exact (near_identity (Ring.inverse (k y)) _ (hy p hp he)).trans
    (Finset.single_le_sum (f := fun p => 2*‖g p y‖) (fun i _ => by positivity) hp)

theorem inverse_l2 (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hu : boundaryUnits D ha)
    (ht : ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure) :
    MemLp (Ring.inverse ∘ leftBoundary D ha) 2 D.surfaceMeasure := by
  have hm := (decode n).comp_memLp' (matrix_inverse_l2 D hn hu ht)
  refine MemLp.ae_eq ?_ hm
  filter_upwards [hu,trace_even D (Nat.succ_pos _) ha] with y hy he
  have h : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem he
  rw [Function.comp_apply,Function.comp_apply,← h,← encode_inverse hy,decode_encode]

theorem interior_inverse_l2 (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    MemLp (fun y => Ring.inverse (closedKernel D ha y)) 2 D.surfaceMeasure := by
  have he := closed_ae D (by omega) ha
  exact MemLp.ae_eq (he.symm.fun_comp Ring.inverse) (matrix_inverse_l2 D hn hi.1 hi.2.2.2)

end Para
end Szego.Geometry
