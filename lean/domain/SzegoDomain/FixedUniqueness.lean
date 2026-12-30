import SzegoDomain.MultiplierContinuity

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open NT
variable {A B A' B' : Space (n+1) → Cl n} {ha : a ∈ D.inner}

def Admissible (D : SmoothDomain (n+1)) {a : W} (ha : a ∈ D.inner) (A B : W → Cl n) :=
  inverseTrace D (leftBoundary D ha) A ∧ inverseTrace D (rightBoundary D ha) B ∧
    ∀ φ : Data n, ∀ x ∈ D.inner, solvesLaplace
      (fun y => A y * leftInput D ha φ y + conjugate (rightInput D ha φ y * B y)) x

def multiplierRight (n : ℕ) : Cl n →L[ℝ] Ops (n+1) :=
  ((ContinuousLinearMap.mul ℝ (Ops (n+1))).flip (gamma 0)).comp
    ((Model.trans (n+1)).comp (encode n))

lemma multiplierRight_injective (n : ℕ) : Function.Injective (multiplierRight n) := by
  intro x y h
  have he := congrArg (· * gamma (0 : Fin (n+1))) h
  change Model.trans (n+1) (encode n x) * gamma 0 * gamma 0 =
    Model.trans (n+1) (encode n y) * gamma 0 * gamma 0 at he
  rw [mul_assoc,mul_assoc,gamma_sq,mul_one,mul_one] at he
  have h1 := congrArg (Model.trans (n+1)) he
  rw [transpose_twice,transpose_twice] at h1
  exact represent_injective n h1

lemma Admissible.split (h : Admissible D ha A B) :
    Multiplies D (encode n ∘ A) ∧ Multiplies D (multiplierRight n ∘ B) := by
  have hi := prescribed_inverse D (lift_trace D (trace_even D (Nat.succ_pos _) ha) h.1)
  refine split_pair D (Nat.succ_pos _) ha hi (scalar_suffices D ha _ _ ?_)
  intro ψ hψ x hx
  let φ := scalarInput (n+1) ψ hψ
  have hφ : evenDatum D φ := scalar_even D ψ hψ
  refine (solves_transfer ?_).mp (h.2.2 (fromData φ) x hx)
  filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
  change encode n (A y * leftInput D ha (fromData φ) y +
      conjugate (rightInput D ha (fromData φ) y * B y)) = combined D ha _ _ φ y
  rw [map_add,encode_mul,encode_bar,encode_mul,lift_left D ha hφ hy,lift_right D ha hφ hy,
    transpose_mul,right_numerator_conversion D 0 ha φ hy,← mul_assoc _ (gamma 0)]
  rfl

lemma common_limit {k : W → Cl n} (h : inverseTrace D k A) (h' : inverseTrace D k A')
    (L : Cl n →L[ℝ] Ops (n+1)) :
    ∀ᵐ y ∂D.surfaceMeasure, ∃ c, angularLimit D (L ∘ A) y c ∧ angularLimit D (L ∘ A') y c := by
  filter_upwards [h,h'] with y hy hz
  obtain ⟨b,hb,ht⟩ := hy
  obtain ⟨c,hc,ht'⟩ := hz
  have e : b = c := (inverse_pair (reverse_inverse hb)).2.symm.trans
    (inverse_pair (reverse_inverse hc)).2
  subst c
  exact ⟨L b,fun _ hr => (L.continuous.tendsto b).comp (ht _ hr),
    fun _ hr => (L.continuous.tendsto b).comp (ht' _ hr)⟩

theorem Admissible.unique (hn : 1 < n) (hc : IsPreconnected D.inner)
    (h : Admissible D ha A B) (h' : Admissible D ha A' B') :
    EqOn A A' D.inner ∧ EqOn B B' D.inner := by
  obtain ⟨hu,hv⟩ := h.split
  obtain ⟨hu',hv'⟩ := h'.split
  have h1 := hu.unique hn hc ha hu' (common_limit h.1 h'.1 _)
  have h2 := hv.unique hn hc ha hv' (common_limit h.2.1 h'.2.1 _)
  exact ⟨fun _ hx => represent_injective n (h1 hx),fun _ hx =>
    multiplierRight_injective n (h2 hx)⟩

end Para
end Szego.Geometry
