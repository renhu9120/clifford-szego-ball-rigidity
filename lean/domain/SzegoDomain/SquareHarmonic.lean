import SzegoDomain.SquareData

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

def rawRight (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) :=
  rightField D j (rightProjection D j (boundaryTurn D j u))

theorem square_conversion (D : SmoothDomain d) (j : Fin d)
    (u : OperatorWall D) {x : V} (hx : x ∈ D.inner) :
    Model.trans d (rawRight D j u x) = gamma j * hardyField D (coords d) (projected D (normalAction D u)) x := by
  have h : rawRight D j u x =
      rotate j (hardyField D (coords d) (projected D (rightAction D (gamma j) (normalAction D u))) x) := by
    unfold rawRight rightField rightProjection boundaryTurn
    rw [turn_twice,turn_twice]
    rfl
  rw [h,right_factor D hx,rotate_apply,transpose_mul,transpose_mul,transpose_gamma,
    transpose_twice,mul_assoc _ (gamma j) (gamma j),gamma_sq,mul_one]

theorem square_order (D : SmoothDomain d) (j : Fin d) (u : OperatorWall D) (B : V → Ops d) {x : V} (hx : x ∈ D.inner) :
    Model.trans d (rawRight D j u x * B x) =
      (Model.trans d (B x) * gamma j) * hardyField D (coords d) (projected D (normalAction D u)) x := by
  rw [transpose_mul,square_conversion D j u hx,mul_assoc]

lemma square_A (D : SmoothDomain d) (hd : 0 < d) (u : OperatorWall D) {x : V} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => ballA D y * hardyField D (coords d) (projected D u) y) x := by
  let T := hardyExtension D hd (axes_frame d)
  have hc : ContDiffAt ℝ 2 (ballA D) x := contDiffAt_const
  have hs : ContDiffAt ℝ 2 (hardyField D (coords d) (projected D u)) x := T.smooth (projected D u) x hx
  have hh : lap (axes d) (hardyField D (coords d) (projected D u)) x = 0 := T.harmonic (projected D u) x hx
  refine ⟨hc.mul hs,?_⟩
  rw [lap_mul hc hs,hh]
  unfold ballA
  simp [lap,pd_const_zero]

theorem square_B (D : SmoothDomain d) (j : Fin d) (a : V) (R : ℝ) (u : OperatorWall D) {x : V} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => Model.trans d (rawRight D j u y * ballB D j a R y)) x := by
  let r := D.surfaceMeasure.real univ / R
  let w := hardyField D (coords d) (projected D (normalAction D u))
  let c := r • (1 : Ops d)
  let v := fun y => coords d (y-a) * w y
  have he : (fun y => Model.trans d (rawRight D j u y * ballB D j a R y)) =ᶠ[𝓝 x]
      fun y => c * v y := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [square_order D j u _ hy,ballB,paravector,map_smul,transpose_mul,transpose_coord,
      transpose_gamma,smul_mul_assoc,mul_assoc _ (gamma j) (gamma j),gamma_sq,mul_one,
      smul_mul_assoc]
    unfold c
    rw [smul_mul_assoc,one_mul]
  have hd := Nat.zero_lt_of_lt j.isLt
  let T := hardyExtension D hd (axes_frame d)
  have hw (y) (hy : y ∈ D.inner) : ContDiffAt ℝ 2 w y := T.smooth (projected D (normalAction D u)) y hy
  have hm := hardy_monogenic D hd (axes_frame d) (projected D (normalAction D u))
  have hl : lap (axes d) v x = 0 := radial_product (axes_frame d) D.isOpen_inner hw hm a hx
  have hv : ContDiffAt ℝ 2 v x :=
    ((coords d).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).mul (hw x hx)
  have hc : ContDiffAt ℝ 2 (fun _ : V => c) x := contDiffAt_const
  refine ⟨(hc.mul hv).congr_of_eventuallyEq he,?_⟩
  rw [lap_congr he,lap_mul hc hv,hl]
  simp [lap,pd_const_zero]


end KS
namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

theorem square_separate (hd : 2 ≤ n+1) (ha : a ∈ D.inner) (R : ℝ)
    (φ : SquareData D) {x : W} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => decode n (ballA D y) * leftSquare hd ha φ y) x ∧
    solvesLaplace (fun y => conjugate (rightSquare hd ha φ y * decode n (ballB D 0 a R y))) x := by
  have he := squareWeight_even hd ha φ
  constructor
  · refine (solves_transfer ?_).mpr (square_A D (Nat.succ_pos _) (squareWeight hd ha φ) hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    have hA : ballA D y ∈ evenAlg (n+1) := (evenAlg _).smul_mem (evenAlg _).one_mem _
    simp only [Function.comp_apply,encode_mul,leftSquare,encode_of_mem hA,
      encode_of_mem (projected_field_even D (Nat.succ_pos _) he hy)]
  · refine (solves_transfer ?_).mpr (square_B D 0 a R (squareWeight hd ha φ) hx)
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    have hB : ballB D 0 a R y ∈ evenAlg (n+1) :=
      (evenAlg _).smul_mem (paravector_even _ _) _
    simp only [Function.comp_apply,encode_bar,encode_mul,rightSquare,encode_of_mem hB,
      encode_of_mem (right_field_even D 0 (boundaryTurn_even D 0 he) hy),rawRight]

end Para
end Szego.Geometry
