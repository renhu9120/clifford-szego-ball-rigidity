import SzegoDomain.WallFredholm
import SzegoDomain.TruncatedConvergence
import SzegoDomain.JumpDuality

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

open NT Variation
variable {φ F : Space (n+1) → Cl n}

open Jump Covariance
variable {s : Side} {p x : Space (n+1)} {r : ℝ} {u : OperatorWall D}

variable {R : Space (n+1) → Cl n}

def garabedianExtension (a : W) (R : W → Cl n) (x : W) :=
  poleData n a x - R x

lemma trace_right_ae (ha : a ∈ D.inner) :
    rightBoundary D ha =ᶠ[ae D.surfaceMeasure] switchSide D (leftBoundary D ha) := by
  filter_upwards [right_even D ha,trace_even D (Nat.succ_pos _) ha,
    boundaryTurn_ae D 0 (szegoTrace D ha).val] with y hv hu he
  have ht : encode n (rightBoundary D ha y) = rightBoundaryKernel D 0 ha y := encode_of_mem hv
  have hw : encode n (leftBoundary D ha y) = (szegoTrace D ha).val y := encode_of_mem hu
  apply represent_injective n
  rw [← encode_apply,← encode_apply,ht,rightBoundaryKernel,he,switchSide,encode_mul,
    barMap_eq,encode_bar,hw,encode_bar,normalCl,regPara_eq,encode_apply,represent_para]
  rfl

lemma regular_wall (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    (hr : R =ᶠ[ae D.surfaceMeasure] decode n ∘ regularRightTrace D 0 ha) :
    garabedianExtension a R =ᶠ[ae D.surfaceMeasure] rightBoundary D ha := by
  have hh : rightBoundaryKernel D 0 ha = fundamentalLp D 0 ha - regularRightTrace D 0 ha :=
    boundary_split D hd 0 (datumLp D ha)
  filter_upwards [hr,fundamental_ae D 0 ha,Lp.coeFn_sub (fundamentalLp D 0 ha)
    (regularRightTrace D 0 ha)] with y hy hu he
  rw [garabedianExtension,poleData,rightBoundary,Function.comp_apply,Function.comp_apply,
    hh,he,Pi.sub_apply,hu,map_sub,hy]; rfl

lemma kernel_wall (hd : 2 ≤ n+1) (ha : a ∈ D.inner)
    (hc : ContinuousOn R (closure D.inner))
    (hr : R =ᶠ[ae D.surfaceMeasure] decode n ∘ regularRightTrace D 0 ha) :
    EqOn (garabedianExtension a R) (switchSide D (closed D ha)) D.boundary := by
  have hu : ContinuousOn (garabedianExtension a R) D.boundary := by
    have hh : ContinuousOn (fundamental (n+1) 0 a) D.boundary := by
      intro y hy
      exact (fundamental_right 0 (show y ≠ a from fun e =>
        (show D.ρ a < 0 from ha).ne (e ▸ hy))).1.continuousAt.continuousWithinAt
    exact ((decode n).continuous.comp_continuousOn hh).sub (hc.mono (wall_closure D))
  have hn : ContinuousOn (normalCl D) D.boundary :=
    (regPara n).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)
  have hv : ContinuousOn (switchSide D (closed D ha)) D.boundary :=
    ((barMap n).continuous.comp_continuousOn ((closed_cont D hd ha).mono (wall_closure D))).mul
      ((barMap n).continuous.comp_continuousOn hn)
  have he : garabedianExtension a R =ᶠ[ae D.surfaceMeasure] switchSide D (closed D ha) := by
    filter_upwards [regular_wall hd ha hr,trace_right_ae ha,closed_trace D hd ha] with y h1 h2 h3
    rw [h1,h2,switchSide,switchSide,h3]
  have hh := wall_ext D hd ((encode n).continuous.comp_continuousOn hu)
    ((encode n).continuous.comp_continuousOn hv) (he.fun_comp (encode n))
  exact fun _ hy => represent_injective n (hh hy)

theorem pointwise_boundary (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :
    ∃ R : W → Cl n, ContDiffOn ℝ ∞ R (closure D.inner) ∧
      EqOn (garabedianExtension a R) (rightKernel D ha) D.inner ∧
      garabedianExtension a R =ᶠ[ae D.surfaceMeasure] rightBoundary D ha ∧
      EqOn (garabedianExtension a R) (switchSide D (closed D ha)) D.boundary := by
  obtain ⟨R,hs,he,hr⟩ := regular_remainder hd ha
  refine ⟨R,hs,?_,regular_wall hd ha hr,kernel_wall hd ha hs.continuousOn hr⟩
  intro y hy
  simp only [garabedianExtension,he hy,rightKernel,Function.comp_apply,garabedian,map_sub,poleData]


end Para
end Szego.Geometry
