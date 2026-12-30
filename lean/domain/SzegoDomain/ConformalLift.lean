import SzegoDomain.ReflectedProjection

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

open Variation
variable {x : Space (n+1)}

namespace Covariance
open NT KS
variable {P : SmoothDomain (n+1)}

variable {C : Chart D P} {f : Space (n+1) → Cl n}

/-- Actual products of spin pullbacks and the time reflection.
The index records the map on the ambient paravector space. -/
inductive Lift {n : ℕ} : SmoothDomain (n+1) → SmoothDomain (n+1) →
    (Space (n+1) → Space (n+1)) → Type where
  | spin {D P : SmoothDomain (n+1)} {C : Chart D P} {S : Chart P D}
      (q : Weights C) (h : Reciprocal C S) : Lift D P C.T
  | mirror {D P : SmoothDomain (n+1)} (h : flipTime n '' D.inner = P.inner) :
      Lift D P (flipTime n)
  | comp {D P Q : SmoothDomain (n+1)} {T U : Space (n+1) → Space (n+1)}
      (a : Lift D P T) (b : Lift P Q U) : Lift D Q (U ∘ T)

variable {T : Space (n+1) → Space (n+1)}

def Lift.input {D P : SmoothDomain (n+1)} {T : W → W} (L : Lift D P T) (s : Side) : (W → Cl n) → W → Cl n :=
  match L with
  | .spin q _ => pull q s
  | .mirror _ => flipPull s
  | .comp a b => a.input s ∘ b.input s

def Lift.output {D P : SmoothDomain (n+1)} {T : W → W} (L : Lift D P T) : (W → Cl n) → W → Cl n :=
  match L with
  | .spin q _ => outputPull q
  | .mirror _ => flipPull .right
  | .comp a b => a.output ∘ b.output

namespace Lift

theorem square (L : Lift D P T) (s : Side) (hf : MemLp f 2 P.surfaceMeasure) :
    MemLp (L.input s f) 2 D.surfaceMeasure := by
  induction L generalizing f with
  | spin q _ => exact q.square s hf
  | mirror h => exact flip_square h s hf
  | comp _ _ i j => exact i (j hf)

theorem iso (L : Lift D P T) (s : Side) {g : W → Cl n}
    (hf : MemLp f 2 P.surfaceMeasure) (hg : MemLp g 2 P.surfaceMeasure) :
    (∫ y, coefficientPair (L.input s f y) (L.input s g y) ∂D.surfaceMeasure) =
      ∫ y, coefficientPair (f y) (g y) ∂P.surfaceMeasure := by
  induction L generalizing f g with
  | spin q _ => exact q.isometry s hf hg
  | mirror h => exact flip_isometry h s f g
  | comp a b i j => exact (i (b.square s hf) (b.square s hg)).trans (j hf hg)

theorem projection (L : Lift D P T) (hd : 2 ≤ n+1) {r : ℝ} (hr : 1 < r)
    {s : Side} {φ ψ : W → Cl n} (hp : HardyProjection s P r φ ψ f) :
    HardyProjection s D r (L.input s φ) (L.input s ψ) (L.input s f) := by
  induction L generalizing φ ψ f with
  | spin q h => exact q.projection h hd hr hp
  | mirror h => exact flip_projection h hp
  | comp _ _ i j => exact i (j hp)

theorem wall (L : Lift D P T) {g : W → Cl n} (he : EqOn f g P.boundary) :
    EqOn (L.output f) (L.output g) D.boundary ∧
    EqOn (L.input .right f) (L.input .right g) D.boundary := by
  induction L generalizing f g with
  | @spin D P C S q _ =>
    exact ⟨fun y hy => congrArg (barMap n (q.A y) * ·) (he (C.wall hy)),
      fun y hy => congrArg (· * q.A y) (he (C.wall hy))⟩
  | @mirror D P h =>
    have hw (y) (hy : y ∈ D.boundary) : flipPull .right f y = flipPull .right g y :=
      congrArg (flipMap n .right) (he ((flipChart h).wall hy))
    exact ⟨fun _ hy => hw _ hy,fun _ hy => hw _ hy⟩
  | comp a b i j => exact ⟨(i (j he).1).1,(i (j he).2).2⟩

theorem intertwine (L : Lift D P T) (g : W → Cl n) :
    EqOn (timesNormal D (L.input .left g)) (L.output (timesNormal P g)) D.boundary ∧
    EqOn (switchSide D (L.input .left g)) (L.input .right (switchSide P g)) D.boundary := by
  induction L generalizing g with
  | spin q _ => exact ⟨timesNormal_intertwines q g,switch_intertwines q g⟩
  | mirror h => exact ⟨flip_timesNormal h g,flip_switch h g⟩
  | comp a b i j =>
    exact ⟨(i (b.input .left g)).1.trans (a.wall (j g).1).1,
      (i (b.input .left g)).2.trans (a.wall (j g).2).2⟩

end Lift

end Covariance
end Para
end Szego.Geometry
