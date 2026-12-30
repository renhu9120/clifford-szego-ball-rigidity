import SzegoDomain.ParaEquiv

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

/-- Use the induced operator norm for the calculus. The real coefficient
inner product is handled separately by trace_pair. -/
scoped instance instClNormedRing (n : ℕ) : NormedRing (Cl n) :=
  NormedRing.induced _ _ (represent n) (represent_injective n)
scoped instance instClNormedAlgebra (n : ℕ) : NormedAlgebra ℝ (Cl n) :=
  NormedAlgebra.induced ℝ _ _ (represent n)
scoped instance instClFinite (n : ℕ) : FiniteDimensional ℝ (Cl n) :=
  Module.Finite.of_basis (bladeBasis n)

def encode (n : ℕ) : Cl n →L[ℝ] Ops (n+1) :=
  (represent n).toLinearMap.toContinuousLinearMap

def decode (n : ℕ) : Ops (n+1) →L[ℝ] Cl n :=
  ((evenEquiv n).symm.toLinearMap.comp
    ((evenPart (n+1)).toLinearMap.codRestrict (evenAlg (n+1)).toSubmodule
      (fun x => part_mem x))).toContinuousLinearMap

lemma encode_apply (x : Cl n) : encode n x = represent n x := rfl

lemma encode_decode (x : Ops (n+1)) : encode n (decode n x) = evenPart (n+1) x := by
  let y : evenAlg (n+1) := ⟨evenPart (n+1) x, part_mem x⟩
  exact congrArg Subtype.val ((evenEquiv n).apply_symm_apply y)

lemma decode_encode (x : Cl n) : decode n (encode n x) = x :=
  (represent_injective n) ((encode_decode _).trans (part_fixed (represent_even x)))

theorem encode_unit_iff (x : Cl n) : IsUnit (encode n x) ↔ IsUnit x := by
  constructor
  · intro h
    have hi : Function.Injective (LinearMap.mulLeft ℝ x) := by
      intro y z he
      change x*y = x*z at he
      apply represent_injective n
      apply h.mul_right_inj.mp
      rw [encode_apply,← map_mul,← map_mul,he]
    obtain ⟨y,hy⟩ := LinearMap.surjective_of_injective hi 1
    change x*y=1 at hy
    exact (Units.mk x y hy (reverse_inverse hy)).isUnit
  exact fun h => h.map (represent n)

lemma encode_inverse {x : Cl n} (hx : IsUnit x) :
    encode n (Ring.inverse x) = Ring.inverse (encode n x) := by
  apply ((encode_unit_iff x).mpr hx).mul_right_inj.mp
  rw [Ring.mul_inverse_cancel _ ((encode_unit_iff x).mpr hx),encode_apply,encode_apply,
    ← map_mul,Ring.mul_inverse_cancel _ hx,map_one]

lemma pd_map {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {f : V → B} {x : V} (L : B →L[ℝ] C)
    (hf : DifferentiableAt ℝ f x) (v : V) :
    pd v (L ∘ f) x = L (pd v f x) :=
  DFunLike.congr_fun (L.hasFDerivAt.comp x hf.hasFDerivAt).fderiv v

lemma lap_map {B C : Type*} [NormedAddCommGroup B] [NormedSpace ℝ B]
    [NormedAddCommGroup C] [NormedSpace ℝ C] {f : V → B} {x : V} (L : B →L[ℝ] C)
    (hf : ContDiffAt ℝ 2 f x) :
    lap (axes d) (L ∘ f) x = L (lap (axes d) f x) := by
  unfold lap
  rw [map_sum]
  refine Finset.sum_congr rfl fun i _ => ?_
  have h : pd (axes d i) (L ∘ f) =ᶠ[𝓝 x] L ∘ pd (axes d i) f :=
    (hf.eventually (by norm_num)).mono fun _ hy => pd_map L (hy.differentiableAt (by norm_num)) _
  unfold pd at *
  rw [h.fderiv_eq]
  exact pd_map L (pd_differentiable hf _) _

lemma solves_map {B C : Type*} [NormedRing B] [NormedAlgebra ℝ B] [NormedRing C]
    [NormedAlgebra ℝ C] (L : B →L[ℝ] C) {f : V → B} {x : V}
    (hf : solvesLaplace f x) : solvesLaplace (L ∘ f) x :=
  ⟨L.contDiff.contDiffAt.comp x hf.1,by rw [lap_map L hf.1,hf.2,map_zero]⟩

lemma solves_congr {B : Type*} [NormedRing B] [NormedAlgebra ℝ B] {f g : V → B} {x : V}
    (he : f =ᶠ[𝓝 x] g) (hf : solvesLaplace f x) : solvesLaplace g x :=
  ⟨hf.1.congr_of_eventuallyEq he.symm,(lap_congr he.symm).trans hf.2⟩

end Para
end Szego.Geometry
