import SzegoDomain.SquareMain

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

inductive Side where
  | left
  | right

def gen (n : ℕ) (i : Fin (n+1)) : Cl n := paraElement (axes (n+1) i)

lemma encode_gen (i : Fin (n+1)) : encode n (gen n i) = paraGenerator 0 i := by
  rw [gen,encode_apply,represent_para,paravector,coords_axis,paraGenerator]

def equation (side : Side) (f : W → Cl n) (x : W) : Prop :=
  match side with
  | .left => leftD (axes (n+1)) (gen n) f x = 0
  | .right => rightD (axes (n+1)) (gen n) f x = 0

def toLeft (side : Side) (n : ℕ) : Cl n →L[ℝ] Ops (n+1) :=
  match side with
  | .left => encode n
  | .right => (rotate 0).comp (encode n)

lemma toLeft_injective (side : Side) : Function.Injective (toLeft side n) := by
  cases side with
  | left => exact represent_injective n
  | right =>
    intro x y h
    have e := congrArg (rotate (0 : Fin (n+1))) h
    simp only [toLeft,ContinuousLinearMap.comp_apply,rotate_twice] at e
    exact represent_injective n e

lemma equation_iff (side : Side) {f : W → Cl n} {x : W} (hf : DifferentiableAt ℝ f x) :
    equation side f x ↔ leftD (axes (n+1)) (coords (n+1) ∘ axes (n+1))
      (toLeft side n ∘ f) x = 0 := by
  have z (w : Cl n) : w = 0 ↔ encode n w = 0 := by
    rw [← (represent_injective n).eq_iff,map_zero];rfl
  cases side with
  | left =>
    have he : encode n (leftD (axes (n+1)) (gen n) f x) =
        gamma 0 * leftD (axes (n+1)) (coords (n+1) ∘ axes (n+1)) (encode n ∘ f) x := by
      simp only [leftD,map_sum,encode_mul,encode_gen,paraGenerator,Function.comp_apply,
        coords_axis,pd_map (encode n) hf,Finset.mul_sum,mul_assoc]
    rw [equation,z,he,toLeft]
    constructor
    · intro h
      have e := congrArg (gamma (0 : Fin (n+1)) * ·) h
      rwa [← mul_assoc,gamma_sq,one_mul,mul_zero] at e
    · intro h
      rw [h,mul_zero]
  | right =>
    have hi := (encode n).differentiableAt.comp x hf
    change _ ↔ leftD _ _ (rotate 0 ∘ (encode n ∘ f)) x = 0
    rw [rotate_dirac_iff 0 hi,equation,z]
    simp only [rightD,map_sum,encode_mul,encode_gen,pd_map (encode n) hf]

lemma equation_harmonic (side : Side) {f : W → Cl n} {x : W}
    (hf : ContDiffAt ℝ 2 f x) (he : ∀ᶠ y in 𝓝 x, equation side f y) :
    solvesLaplace f x := by
  let T := toLeft side n
  have hs : ContDiffAt ℝ 2 (T ∘ f) x := T.contDiff.contDiffAt.comp x hf
  have hv : leftD (axes (n+1)) (coords (n+1) ∘ axes (n+1)) (T ∘ f) =ᶠ[𝓝 x] fun _ => 0 := by
    filter_upwards [hf.eventually (by norm_num),he] with y hy hh
    exact (equation_iff side (hy.differentiableAt (by norm_num))).mp hh
  refine ⟨hf,?_⟩
  apply toLeft_injective side
  rw [map_zero,← lap_map _ hf,← dirac_squared (axes_frame (n+1)) hs]
  change ∑ i, _ * fderiv ℝ (leftD _ _ (T ∘ f)) x (axes (n+1) i) = 0
  rw [hv.fderiv_eq,fderiv_const_apply]
  simp

end Para
end Szego.Geometry
