import SzegoDomain.ReflectedHardy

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

variable {r : ℝ} (h : flipTime n '' D.inner = P.inner)

include h

theorem flip_onto (s : Side) (hf : MemLp f 2 D.surfaceMeasure) :
    ∃ g : W → Cl n, MemLp g 2 P.surfaceMeasure ∧ flipPull s g = f :=
  ⟨_,flip_square (flip_reverse h) s hf,flip_undo s f⟩

theorem flip_projection {s : Side} {φ ψ : W → Cl n} (hp : HardyProjection s P r φ ψ f) :
    HardyProjection s D r (flipPull s φ) (flipPull s ψ) (flipPull s f) := by
  refine ⟨flip_square h s hp.1,flip_square h s hp.2.1,flip_hardy h hp.2.2.1,?_⟩
  intro g G hg ht
  have hh := hp.2.2.2 _ _ (flip_square (flip_reverse h) s hg) (flip_hardy (flip_reverse h) ht)
  have he := flip_isometry h s (flipPull s g) (fun y => φ y - ψ y)
  rw [flip_undo] at he
  refine Eq.trans (integral_congr_ae ?_) (he.trans hh)
  exact Eventually.of_forall fun y => by simp only [flipPull,Function.comp_apply,map_sub]

theorem flip_timesNormal (g : W → Cl n) :
    EqOn (timesNormal D (flipPull .left g)) (flipPull .right (timesNormal P g)) D.boundary := by
  intro y hy
  simp only [timesNormal,flipPull,flipMap,Function.comp_apply,neg_apply,grade_mul,
    flip_normal h hy,map_neg,grade_twice,neg_mul,neg_neg]

theorem flip_switch (g : W → Cl n) :
    EqOn (switchSide D (flipPull .left g)) (flipPull .right (switchSide P g)) D.boundary := by
  intro y hy
  simp only [switchSide,flipPull,flipMap,Function.comp_apply,neg_apply,grade_mul,
    flip_normal h hy,map_neg,grade_bar,grade_twice,mul_neg,neg_neg]


end Covariance
end Para
end Szego.Geometry
