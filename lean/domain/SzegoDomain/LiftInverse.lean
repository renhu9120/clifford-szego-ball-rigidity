import SzegoDomain.ConformalLift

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

variable {T : Space (n+1) → Space (n+1)}

namespace Lift

lemma congr_ae (L : Lift D P T) (s : Side) {g : W → Cl n}
    (he : f =ᶠ[MeasureTheory.ae P.surfaceMeasure] g) :
    L.input s f =ᶠ[MeasureTheory.ae D.surfaceMeasure] L.input s g := by
  induction L generalizing f g with
  | @spin D P C S q h =>
    filter_upwards [q.ae he] with y hy
    change f (C.T y) = g (C.T y) at hy
    cases s <;> simp only [input,pull,leftPull,rightPull,hy]
  | mirror h =>
    filter_upwards [(flip_measure h).quasiMeasurePreserving.ae he] with y hy
    exact congrArg (flipMap n s) hy
  | comp _ _ i j => exact i (j he)

def backLift {D P : SmoothDomain (n+1)} {T : W → W} (L : Lift D P T) :
    Σ U : W → W, Lift P D U :=
  match L with
  | @spin _ _ _ _ S q h => ⟨S.T,.spin (q.inverse h) ⟨h.target,h.source⟩⟩
  | .mirror h => ⟨flipTime n,.mirror (flip_reverse h)⟩
  | .comp a b => ⟨_,b.backLift.2.comp a.backLift.2⟩

theorem undo (L : Lift D P T) (s : Side) (f : W → Cl n) :
    L.input s (L.backLift.2.input s f) =ᶠ[MeasureTheory.ae D.surfaceMeasure] f := by
  induction L generalizing f with
  | @spin D P C S q h =>
    exact D.ae_mem_boundary.mono fun _ hy => (q.paired h).undo s f (wall_closure D hy)
  | mirror h => exact EventuallyEq.of_eq (flip_undo s f)
  | comp a b i j => exact (a.congr_ae s (j _)).trans (i f)

theorem onto (L : Lift D P T) (s : Side) (hf : MemLp f 2 D.surfaceMeasure) :
    ∃ g : W → Cl n, MemLp g 2 P.surfaceMeasure ∧
      L.input s g =ᶠ[MeasureTheory.ae D.surfaceMeasure] f :=
  ⟨_,L.backLift.2.square s hf,L.undo s f⟩

theorem hardy (L : Lift D P T) (hd : 2 ≤ n+1) {r : ℝ} (hr : 1 < r)
    {s : Side} {φ : W → Cl n} (hm : MemLp φ 2 P.surfaceMeasure) (hp : HardyTrace s P r f φ) :
    HardyTrace s D r (L.input s f) (L.input s φ) := by
  induction L generalizing φ f with
  | spin q h => exact q.hardy h hd hm (hp.to_pair hr) hr
  | mirror h => exact flip_hardy h hp
  | comp a b i j => exact i (b.square s hm) (j hm hp)

theorem hardy_onto (L : Lift D P T) (hd : 2 ≤ n+1) {r : ℝ} (hr : 1 < r)
    {s : Side} {φ : W → Cl n} (hm : MemLp φ 2 D.surfaceMeasure) (hp : HardyTrace s D r f φ) :
    ∃ g G : W → Cl n, MemLp g 2 P.surfaceMeasure ∧ HardyTrace s P r G g ∧
      L.input s g =ᶠ[MeasureTheory.ae D.surfaceMeasure] φ :=
  ⟨_,_,L.backLift.2.square s hm,L.backLift.2.hardy hd hr hm hp,L.undo s φ⟩

end Lift

end Covariance
end Para
end Szego.Geometry
