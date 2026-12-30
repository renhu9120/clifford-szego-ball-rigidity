import SzegoDomain.BallMultipliers

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

/-- Smooth boundary data, represented by smooth ambient extensions.
Only the restriction of the data to the wall enters either projection. -/
def evenDatum (D : SmoothDomain d) (φ : SmoothData d) : Prop :=
  ∀ y ∈ D.boundary, φ.val y ∈ evenAlg d

lemma scalar_even (D : SmoothDomain d) (ψ : V → ℝ) (h : ContDiff ℝ ∞ ψ) :
    evenDatum D (scalarInput d ψ h) :=
  fun _ _ => (evenAlg d).smul_mem (evenAlg d).one_mem _

def evenFirst (D : SmoothDomain d) {a : V} (ha : a ∈ D.inner) : Prop :=
  ∃ A : V → Ops d, (∀ x ∈ D.inner, A x ∈ evenAlg d) ∧
    prescribed D (szegoTrace D ha).val A ∧
    ∀ φ : SmoothData d, evenDatum D φ → ∀ x ∈ D.inner,
      solvesLaplace (fun y => A y * firstNumerator D ha φ y) x

def evenSum (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner) : Prop :=
  ∃ A B : V → Ops d, (∀ x ∈ D.inner, A x ∈ evenAlg d ∧ B x ∈ evenAlg d) ∧
    prescribed D (szegoTrace D ha).val A ∧ prescribed D (rightBoundaryKernel D j ha) B ∧
    ∀ φ : SmoothData d, evenDatum D φ → ∀ x ∈ D.inner,
      solvesLaplace (fun y => A y * firstNumerator D ha φ y +
        Model.trans d (rightNumerator D j ha φ y * B y)) x

theorem even_first_iff_ball {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner) :
    evenFirst D ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨A,_,ht,hs⟩
    exact scalar_first_ball D hn hc ha A (prescribed_inverse D ht)
      (fun ψ hψ => hs _ (scalar_even D ψ hψ))
  · rintro ⟨R,hr,he⟩
    exact ⟨ballA D,fun _ _ => (evenAlg _).smul_mem (evenAlg _).one_mem _,
      ballA_prescribed D (by omega) ha hr he,fun φ _ _ hx =>
        ballA_harmonic D (Nat.succ_pos _) ha φ hx⟩

theorem even_sum_iff_ball {n : ℕ} (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : Space (n+1)} (ha : a ∈ D.inner) :
    evenSum D 0 ha ↔ ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  constructor
  · rintro ⟨A,B,_,ht,hb,hs⟩
    let C := fun y => Model.trans (n+1) (B y) * gamma 0
    apply scalar_sum_ball D hn hc ha A C (prescribed_pair D 0 ht hb)
    intro ψ hψ x hx
    let φ := scalarInput (n+1) ψ hψ
    have h := hs φ (scalar_even D ψ hψ) x hx
    have he : combined D ha A C φ =ᶠ[𝓝 x] fun y => A y * firstNumerator D ha φ y +
        Model.trans (n+1) (rightNumerator D 0 ha φ y * B y) := by
      filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
      rw [summand_order D 0 ha φ B hy]
      rfl
    exact ⟨h.1.congr_of_eventuallyEq he,(lap_congr he).trans h.2⟩
  · rintro ⟨R,hr,he⟩
    have hd : 2 ≤ n+1 := by omega
    refine ⟨ballA D,ballB D 0 a R,fun x _ =>
      ⟨(evenAlg _).smul_mem (evenAlg _).one_mem _,
       (evenAlg _).smul_mem (paravector_even 0 (x-a)) _⟩,
      ballA_prescribed D hd ha hr he,ballB_prescribed D hd 0 ha hr he,?_⟩
    intro φ _ x hx
    have h := ballA_harmonic D (Nat.succ_pos _) ha φ hx
    have k := ballB_harmonic D 0 ha R φ hx
    exact ⟨h.1.add k.1,by rw [lap_add_algebra h.1 k.1,h.2,k.2,add_zero]⟩

end Szego.Geometry
