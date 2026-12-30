import SzegoDomain.ParaFields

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

def inverseTrace (D : SmoothDomain (n+1)) (k A : W → Cl n) : Prop :=
  ∀ᵐ y ∂D.surfaceMeasure, ∃ c : Cl n, c * k y = 1 ∧
    ∀ r : ℝ, 1 < r → Tendsto A (coneFilter D y r) (𝓝 c)

theorem lift_trace (D : SmoothDomain (n+1)) {k : OperatorWall D}
    (hk : ∀ᵐ y ∂D.surfaceMeasure, k y ∈ evenAlg (n+1)) {A : W → Cl n}
    (ht : inverseTrace D (decode n ∘ k) A) : prescribed D k (encode n ∘ A) := by
  filter_upwards [ht,hk] with y hy hv
  obtain ⟨c,hc,hlim⟩ := hy
  refine ⟨encode n c,?_,fun r hr => (encode n).continuous.continuousAt.tendsto.comp (hlim r hr)⟩
  have he := congrArg (represent n) hc
  rw [Function.comp_apply,map_mul,map_one,← encode_apply (decode _ _),encode_of_mem hv] at he
  exact he

theorem lower_trace (D : SmoothDomain (n+1)) {k : OperatorWall D}
    (hk : ∀ᵐ y ∂D.surfaceMeasure, k y ∈ evenAlg (n+1)) {A : W → Ops (n+1)}
    (ht : prescribed D k A) : inverseTrace D (decode n ∘ k) (decode n ∘ A) := by
  filter_upwards [ht,hk] with y hy hv
  obtain ⟨c,hc,hlim⟩ := hy
  have hu := (Units.mk (k y) c (reverse_inverse hc) hc).isUnit
  have hi : IsUnit (decode n (k y)) :=
    (encode_unit_iff _).mp (by rwa [encode_of_mem hv])
  have he : encode n (Ring.inverse (decode n (k y))) = c := by
    rw [encode_inverse hi,encode_of_mem hv]
    exact (inverse_pair (reverse_inverse hc)).2
  refine ⟨decode n c,?_,fun r hr => (decode n).continuous.continuousAt.tendsto.comp (hlim r hr)⟩
  rw [← he,decode_encode,Function.comp_apply,Ring.inverse_mul_cancel _ hi]

lemma solves_transfer {f : W → Cl n} {g : W → Ops (n+1)} {x : W}
    (he : encode n ∘ f =ᶠ[𝓝 x] g) : solvesLaplace f x ↔ solvesLaplace g x := by
  refine ⟨fun hf => solves_congr he (solves_map (encode n) hf),?_⟩
  intro hg
  have h := solves_map (decode n) (solves_congr he.symm hg)
  rwa [show decode n ∘ encode n ∘ f = f from funext fun y => decode_encode _] at h

lemma lift_left (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) {φ : SmoothData (n+1)}
    (hφ : evenDatum D φ) {x : W} (hx : x ∈ D.inner) :
    encode n (leftInput D ha (fromData φ) x) = firstNumerator D ha φ x := by
  rw [encode_left D ha _ hx]
  unfold firstNumerator firstInput
  rw [Function.comp_apply,data_same D _ hφ]
  rfl

lemma lift_right (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) {φ : SmoothData (n+1)}
    (hφ : evenDatum D φ) {x : W} (hx : x ∈ D.inner) :
    encode n (rightInput D ha (fromData φ) x) = rightNumerator D 0 ha φ x := by
  rw [encode_right D ha _ hx]
  unfold rightNumerator
  rw [data_same D _ hφ]

lemma right_even (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) :
    ∀ᵐ y ∂D.surfaceMeasure, rightBoundaryKernel D 0 ha y ∈ evenAlg (n+1) :=
  boundaryTurn_even D 0 (trace_even D (Nat.succ_pos _) ha)

lemma encode_mul (x y : Cl n) : encode n (x*y) = encode n x * encode n y :=
  map_mul (represent n) x y

lemma encode_bar (x : Cl n) : encode n (conjugate x) = Model.trans (n+1) (encode n x) :=
  represent_conjugate x

end Para
end Szego.Geometry
