import SzegoDomain.PolynomialColumn

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

def singleColumn (d : ℕ) : Spin d →L[ℝ] Ops d :=
  (ContinuousLinearMap.smulRightL ℝ (Spin d) (Spin d))
    (ContinuousLinearMap.proj (fun _ : Fin d => false))

theorem one_column (D : SmoothDomain d) (hd : 2 < d) {a : V} (ha : a ∈ D.inner)
    {U : V → Spin d} {q : Spin d} (hq : q ≠ 0)
    (hs : ∀ x ∈ D.inner, ContDiffAt ℝ 2 U x)
    (hh : ∀ x ∈ D.inner, lap (axes d) U x = 0)
    (hi : ∀ x ∈ D.inner, szegoKernel D ha x (U x) = q)
    (hb : GrowthNear D U m) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let L := singleColumn d
  have hn : L q ≠ 0 := by
    intro he
    have ht := DFunLike.congr_fun he (fun _ => 1)
    change (1:ℝ) • q = 0 at ht
    exact hq ((one_smul ℝ q).symm.trans ht)
  refine polynomial_column_ball D hd ha (U := L ∘ U) hn
    (fun _ hx => L.contDiff.contDiffAt.comp _ (hs _ hx)) ?_ ?_ (hb.linear L)
  · intro x hx
    rw [Para.lap_map L (hs x hx),hh x hx,map_zero]
  · intro x hx
    ext z : 1
    change szegoKernel D ha x (z (fun _ => false) • U x) = z (fun _ => false) • q
    rw [map_smul,hi x hx]

end KS
namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

theorem interior_inverse_ball (D : SmoothDomain (n+1)) (hn : 1 < n)
    {a : W} {ha : a ∈ D.inner} (hi : InteriorInverse D ha) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  exact polynomial_column_ball D (by omega) ha (U := Ring.inverse ∘ szegoKernel D ha)
    (q := 1) one_ne_zero (fun _ hx => inverse_smooth D ha hx (szego_units D hi hx))
    (fun x hx => lap_inverse_transfer D ha hi.2.1 hx (hi.2.2.1 x hx).2)
    (fun x hx => Ring.mul_inverse_cancel _ (szego_units D hi hx))
    (m := growthOrder (n+1)) (inverse_polynomial D hn hi)

/-- Theorem 3.1, for the trace-closure formulation of the two Hardy spaces. -/
theorem six_conditions (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (First D ha ↔ centred) ∧ (Both D ha ↔ centred) ∧ (LocalInverse D ha ↔ centred) ∧
    (InteriorInverse D ha ↔ centred) ∧ (Unweighted D ha ↔ centred) := by
  obtain ⟨h₂,h₃,h₄,h₆,h₅⟩ := five_conditions D hn hc ha
  exact ⟨h₂,h₃,h₄,⟨fun hi => interior_inverse_ball D hn hi,h₅⟩,h₆⟩

end Para
end Szego.Geometry
