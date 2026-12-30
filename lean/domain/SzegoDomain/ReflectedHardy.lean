import SzegoDomain.ReflectedArea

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

def flipMap (n : ℕ) (side : Side) : Cl n →L[ℝ] Cl n :=
  match side with
  | .left => grade n
  | .right => -grade n

def flipPull (side : Side) (f : W → Cl n) := flipMap n side ∘ (f ∘ flipTime n)

lemma flip_undo (s : Side) (g : W → Cl n) : flipPull s (flipPull s g) = g := by
  funext y
  cases s <;> simp only [flipPull,Function.comp_apply,flip_twice,flipMap,neg_apply,
    map_neg,grade_twice,neg_neg]

lemma flip_pair (s : Side) (u v : Cl n) :
    coefficientPair (flipMap n s u) (flipMap n s v) = coefficientPair u v := by
  cases s with
  | left => exact grade_pair _ _
  | right =>
    change coefficientPair (-grade n u) (-grade n v) = _
    rw [← grade_pair u v]
    simp [coefficientPair]

include h

lemma flip_dist_le (y : W) :
    infDist y D.boundary ≤ infDist (flipTime n y) P.boundary := by
  apply (le_infDist (P.boundary_nonempty (Nat.succ_pos n))).mpr
  intro z hz
  have hw : flipTime n z ∈ D.boundary := (flipChart (flip_reverse h)).wall hz
  have he := infDist_le_dist_of_mem (x := y) hw
  rwa [← (flipTime n).isometry.dist_eq y (flipTime n z),flip_twice] at he

lemma flip_cone (p : W) (_ : p ∈ D.boundary) (y : W) (hy : InCone D r p y) :
    InCone P r (flipTime n p) (flipTime n y) := by
  refine ⟨(flipChart h).bij.mapsTo hy.1,?_⟩
  have he := flip_dist_le (flip_reverse h) (flipTime n y)
  rw [flip_twice] at he
  rw [(flipTime n).isometry.dist_eq,le_antisymm he (flip_dist_le h y)]
  exact hy.2

theorem flip_square (s : Side) (hf : MemLp f 2 P.surfaceMeasure) :
    MemLp (flipPull s f) 2 D.surfaceMeasure :=
  (flipMap n s).comp_memLp' (hf.comp_measurePreserving (flip_measure h))

theorem flip_isometry (s : Side) (f g : W → Cl n) :
    (∫ y, coefficientPair (flipPull s f y) (flipPull s g y) ∂D.surfaceMeasure) =
      ∫ y, coefficientPair (f y) (g y) ∂P.surfaceMeasure := by
  simp only [flipPull,Function.comp_apply,flip_pair]
  exact (flip_measure h).integral_comp (flipTime n).toHomeomorph.measurableEmbedding
    (fun y => coefficientPair (f y) (g y))

theorem flip_hardy {s : Side} {φ : W → Cl n} (hp : HardyTrace s P r f φ) :
    HardyTrace s D r (flipPull s f) (flipPull s φ) := by
  have hm := flip_measure h
  refine ⟨?_,maximal_iff.mpr ?_,?_⟩
  · intro y hy
    obtain ⟨hf,he⟩ := hp.1 _ ((flipChart h).bij.mapsTo hy)
    have hf' : ContDiffAt ℝ 1 f (flipTime n y) := hf
    have hu := hf'.comp y (flipTime n).toContinuousLinearEquiv.contDiff.contDiffAt
    refine ⟨(flipMap n s).contDiff.contDiffAt.comp _ hu,?_⟩
    have ht := flip_chain h hy (hf'.differentiableAt one_ne_zero)
    cases s with
    | left =>
      change DL (reflected f) y = 0
      rw [ht.1,show DL f (flipTime n y) = 0 from he,map_zero,neg_zero]
    | right =>
      have hd : DifferentiableAt ℝ (reflected f) y :=
        ((grade n).contDiff.contDiffAt.comp y hu).differentiableAt one_ne_zero
      change DR (fun z => -reflected f z) y = 0
      have hh : DR (reflected f) y = 0 := by
        rw [ht.2,show DR f (flipTime n y) = 0 from he,map_zero,neg_zero]
      simp only [DR,rightD,pd,hd.hasFDerivAt.fun_neg.fderiv,neg_apply,neg_mul,
        Finset.sum_neg_distrib,neg_eq_zero]
      exact hh
  · apply HasConeBound.map _ (flipMap n s)
    obtain ⟨g,hg,hb⟩ := maximal_iff.mp hp.2.1
    refine ⟨g ∘ flipTime n,hg.comp_measurePreserving hm,?_⟩
    filter_upwards [D.ae_mem_boundary,hm.quasiMeasurePreserving.ae hb] with y hy hz
    exact fun _ hx => hz _ (flip_cone h y hy _ hx)
  · filter_upwards [D.ae_mem_boundary,hm.quasiMeasurePreserving.ae hp.2.2] with y hy hz
    have ht := cone_map (C := flipChart h) (r := r) (s := r) (flip_cone h) hy
    exact ((flipMap n s).continuous.tendsto _).comp (hz.comp ht)


end Covariance
end Para
end Szego.Geometry
