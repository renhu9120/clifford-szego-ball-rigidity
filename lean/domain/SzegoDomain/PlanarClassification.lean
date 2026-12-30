import SzegoDomain.PlanarIndex
import SzegoDomain.SzegoCount

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

open ComponentFlux Para

/-- The total order of the zeros of the actual Szegő kernel with a fixed
interior pole. Each boundary component is counted exactly once. -/
theorem zero_count (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    zeroCount (szego_counted hD hp) = walls D - 1 := by
  have hs := sphereArea_pos (by decide : 0 < 2)
  have he := (szego_counted hD hp).index.symm.trans (szego_flux hD hp)
  have ht := mul_left_cancel₀ (by positivity : (2:ℝ)*sphereArea 2 ≠ 0) he
  exact_mod_cast ht

theorem planar_kernels (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    (∀ x ∈ D.boundary, closed D hp x ≠ 0) ∧
    (∀ x ∈ D.inner, x ≠ p → rightKernel D hp x ≠ 0) ∧
    zeroCount (szego_counted hD hp) = walls D - 1 :=
  ⟨szego_wall_free hD hp,garabedian_free hD hp,zero_count hD hp⟩

theorem zero_free (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    ZeroFree hp ↔ walls D = 1 := by
  rw [← no_zeros_iff hD hp,zero_count hD hp]
  have := walls_pos D
  omega

theorem fixed_iff (hD : IsPreconnected D.inner) (hp : p ∈ D.inner) :
    (First D hp ↔ walls D = 1) ∧ (Both D hp ↔ walls D = 1) := by
  rw [first_iff (szego_wall_free hD hp) (garabedian_free hD hp),
    both_iff (szego_wall_free hD hp)]
  exact ⟨zero_free hD hp,zero_free hD hp⟩

theorem all_poles (hD : IsPreconnected D.inner) :
    (∃ p, ∃ hp : p ∈ D.inner, First D hp) ↔
      (∀ p, ∀ hp : p ∈ D.inner, Both D hp) := by
  constructor
  · rintro ⟨p,hp,h⟩ y hy
    exact (fixed_iff hD hy).2.mpr ((fixed_iff hD hp).1.mp h)
  · intro h
    obtain ⟨p,hp⟩ := D.exists_neg
    exact ⟨p,hp,(first_both hD (p := p) hp).mpr (h _ hp)⟩

theorem planar_dirichlet (hD : IsPreconnected D.inner) (hc : IsPreconnected D.boundary)
    (hp : p ∈ D.inner) (u : SquareData D) (hr : 1 < r) :
    let F := fixedField (by decide) hp (leftInv hp) (rightInv hp) u
    DirichletSolution D r u.val F ∧ ∀ G, DirichletSolution D r u.val G → EqOn G F D.inner := by
  have h := (zero_free hD hp).mpr (one_wall.mpr hc)
  exact ⟨h.dirichlet u hr,fun _ hg => h.unique_solution u hr hg⟩

theorem planar_estimate (hD : IsPreconnected D.inner) (hc : IsPreconnected D.boundary)
    (hp : p ∈ D.inner) (hr : 1 < r) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ u : SquareData D,
      maximalNorm D r (fun x => leftInv hp x * leftSquare (by decide) hp u x) +
      maximalNorm D r (fun x => conjugate (rightSquare (by decide) hp u x * rightInv hp x)) ≤
        C * dataNorm D u :=
  ((zero_free hD hp).mpr (one_wall.mpr hc)).estimate hr


end Szego.Geometry.Counting
