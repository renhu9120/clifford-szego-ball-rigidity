import SzegoDomain.ParaDivision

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

def InteriorInverse (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  boundaryUnits D ha ∧
  (∀ x ∈ D.inner, IsUnit (kernel D ha x)) ∧
  (∀ x ∈ D.inner, solvesLaplace (Ring.inverse ∘ kernel D ha) x) ∧
  ∀ φ : Data n, MemLp (firstTerm D ha φ) 2 D.surfaceMeasure

def Unweighted (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) : Prop :=
  boundaryUnits D ha ∧ ∀ φ : Data n,
    MemLp (firstTerm D ha φ) 2 D.surfaceMeasure ∧
    MemLp (secondTerm D ha φ) 2 D.surfaceMeasure ∧
    (∫ y, coefficientPair (firstTerm D ha φ y) (secondTerm D ha φ y) ∂D.surfaceMeasure) = 0

lemma mem_of_rep (D : SmoothDomain (n+1)) {f : W → Cl n} {u : OperatorWall D}
    (he : encode n ∘ f =ᶠ[ae D.surfaceMeasure] u) : MemLp f 2 D.surfaceMeasure := by
  apply MemLp.ae_eq _ ((decode n).comp_memLp u)
  filter_upwards [he] with y hy
  exact (congrArg (decode n) hy.symm).trans (decode_encode _)

theorem pair_integrable (D : SmoothDomain (n+1)) {f g : W → Cl n}
    (hf : MemLp f 2 D.surfaceMeasure) (hg : MemLp g 2 D.surfaceMeasure) :
    Integrable (fun y => coefficientPair (f y) (g y)) D.surfaceMeasure := by
  have ht := (Model.trans (n+1)).comp_memLp' ((encode n).comp_memLp' hf)
  have hi := ht.integrable_mul ((encode n).comp_memLp' hg)
  have hm := (Model.tr (n+1)).integrable_comp hi
  refine (hm.const_mul ((2:ℝ)^(n+1))⁻¹).congr (Eventually.of_forall fun y => ?_)
  change ((2:ℝ)^(n+1))⁻¹ * Model.tr (n+1)
    (Model.trans (n+1) (represent n (f y)) * represent n (g y)) = _
  rw [trace_pair,inv_mul_cancel_left₀ (by positivity : (2:ℝ)^(n+1) ≠ 0)]

theorem inner_transfer (D : SmoothDomain (n+1)) {f g : W → Cl n} {u v : OperatorWall D}
    (he : encode n ∘ f =ᶠ[ae D.surfaceMeasure] u)
    (hg : encode n ∘ g =ᶠ[ae D.surfaceMeasure] v) :
    ⟪toHilbert D u,toHilbert D v⟫ =
      2^(n+1) * ∫ y, coefficientPair (f y) (g y) ∂D.surfaceMeasure := by
  rw [surface_inner,← integral_const_mul]
  apply integral_congr_ae
  filter_upwards [he,hg] with y hy hz
  rw [← hy,← hz]
  exact trace_pair _ _

theorem centre_unweighted (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    Unweighted D ha := by
  obtain ⟨c,hc,hw,_⟩ := kernel_centre D hd ha hr he
  have hu : boundaryUnits D ha := hw.mono fun _ hy => by rw [hy]; exact scalar_unit hc.ne'
  refine ⟨hu,?_⟩
  intro φ
  let u := inputLp D φ
  have hv : (weightLp D ha φ : W → Ops (n+1)) =ᶠ[ae D.surfaceMeasure]
      fun y => (szegoTrace D ha).val y * u y := by
    filter_upwards [inputLp_ae D φ,weighted_ae D (szegoTrace D ha).val (asData φ)] with y hy hz
    exact hz.trans (congrArg ((szegoTrace D ha).val y * ·) hy.symm)
  obtain ⟨h1,h2⟩ := centre_term_values D hd 0 ha hr he u _ hv
  have hf : encode n ∘ firstTerm D ha φ =ᶠ[ae D.surfaceMeasure] szegoProjection D u := by
    filter_upwards [hu,encode_terms D ha φ,h1] with y hy ht hz
    exact (ht hy).2.1.trans hz
  have hg : encode n ∘ secondTerm D ha φ =ᶠ[ae D.surfaceMeasure]
      (u - szegoProjection D u : OperatorWall D) := by
    filter_upwards [hu,encode_terms D ha φ,h2] with y hy ht hz
    exact (ht hy).2.2.trans hz
  have hp := projection_orthogonal D u
  rw [inner_transfer D hf hg] at hp
  exact ⟨mem_of_rep D hf,mem_of_rep D hg,(mul_eq_zero.mp hp).resolve_left (by positivity)⟩

theorem centre_interior (D : SmoothDomain (n+1)) (hd : 2 ≤ n+1)
    {a : W} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    InteriorInverse D ha := by
  obtain ⟨c,hc,_,hi⟩ := kernel_centre D hd ha hr he
  obtain ⟨hu,hw⟩ := centre_unweighted D hd ha hr he
  refine ⟨hu,fun _ hx => by rw [hi _ hx]; exact scalar_unit hc.ne',?_,fun φ => (hw φ).1⟩
  intro x hx
  have eq : (fun _ => Ring.inverse (c • (1 : Cl n))) =ᶠ[𝓝 x] Ring.inverse ∘ kernel D ha :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun y hy => congrArg Ring.inverse (hi y hy).symm
  exact solves_congr eq ⟨contDiffAt_const,by simp [lap,pd_const_zero]⟩

/-- Intermediate implications in Theorem 3.1. ClosedInverse makes the regular
representative explicit. The final two assertions are implications. -/
theorem main_directions (D : SmoothDomain (n+1)) (hn : 1 < n)
    (hc : IsPreconnected D.inner) {a : W} (ha : a ∈ D.inner) :
    let centred := ∃ R : ℝ, 0 < R ∧ D.inner = ball a R
    (First D ha ↔ centred) ∧ (Both D ha ↔ centred) ∧ (ClosedInverse D ha ↔ centred) ∧
    (centred → InteriorInverse D ha) ∧ (centred → Unweighted D ha) := by
  obtain ⟨h₁,h₂⟩ := representations D hn hc ha
  refine ⟨h₁,h₂,closed_iff D hn hc ha,?_,?_⟩
  · rintro ⟨R,hr,he⟩
    exact centre_interior D (by omega) ha hr he
  · rintro ⟨R,hr,he⟩
    exact centre_unweighted D (by omega) ha hr he

end Para
end Szego.Geometry
