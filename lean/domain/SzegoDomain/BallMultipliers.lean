import SzegoDomain.Approach

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

def ballA (D : SmoothDomain d) (_ : V) : Ops d :=
  D.surfaceMeasure.real univ • (1 : Ops d)

def ballB (D : SmoothDomain d) (j : Fin d) (a : V) (R : ℝ) (x : V) :=
  (D.surfaceMeasure.real univ / R) • paravector j (x-a)

lemma ballA_prescribed (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner)
    {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    prescribed D (szegoTrace D ha).val (ballA D) := by
  have h := projected_centre D hd ha hr he
  have h0 := centre_diagonal D hd ha hr he
  rw [h.interior (by omega) ha] at h0
  filter_upwards [h.trace] with y hy
  refine ⟨ballA D y,?_,fun _ _ => tendsto_const_nhds⟩
  rw [hy,ballA,smul_mul_assoc,one_mul]
  exact h0

lemma ballB_prescribed (D : SmoothDomain d) (hd : 2 ≤ d) (j : Fin d)
    {a : V} (ha : a ∈ D.inner) {R : ℝ} (hr : 0 < R) (he : D.inner = ball a R) :
    prescribed D (rightBoundaryKernel D j ha) (ballB D j a R) := by
  have h := projected_centre D hd ha hr he
  have h0 := centre_diagonal D hd ha hr he
  rw [h.interior (by omega) ha] at h0
  have s := smooth_surface D hd
  filter_upwards [h.trace,s.support.1,boundaryTurn_ae D j (szegoTrace D ha).val] with y hy hp ht
  have hR := hp
  rw [he,frontier_ball a hr.ne',mem_sphere,dist_eq_norm] at hR
  have hm (z) (hz : z ∈ closure D.inner) : ‖z-a‖ ≤ ‖y-a‖ := by
    rw [he,closure_ball a hr.ne',mem_closedBall,dist_eq_norm] at hz
    rwa [hR]
  have hn := far_normal s hp (hR.symm ▸ hr) hm
  rw [hR] at hn
  have hs : Continuous (ballB D j a R) := by unfold ballB paravector;fun_prop
  refine ⟨ballB D j a R y,?_,fun _ _ => hs.continuousWithinAt⟩
  have ht' : D.surfaceMeasure.real univ • Model.trans d ((szegoTrace D ha).val y) = 1 := by
    rw [hy,← map_smul,h0,transpose_one]
  unfold rightBoundaryKernel
  rw [ht,normal_parity,ballB,paravector,hn,map_smul,mul_smul_comm,smul_smul,
    div_mul_cancel₀ _ hr.ne',smul_mul_assoc,← mul_smul_comm,← smul_mul_assoc,ht',one_mul,
    normalMatrix,← mul_assoc,mul_assoc (gamma j),cliff_sq (axes_frame d),s.normal y hp,
    one_pow,one_smul,mul_one,gamma_sq]

lemma ballA_harmonic (D : SmoothDomain d) (hd : 0 < d) {a : V} (ha : a ∈ D.inner)
    (φ : SmoothData d) {x : V} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => ballA D y * firstNumerator D ha φ y) x := by
  let T := hardyExtension D hd (axes_frame d)
  have hc : ContDiffAt ℝ 2 (ballA D) x := contDiffAt_const
  have hs : ContDiffAt ℝ 2 (firstNumerator D ha φ) x := T.smooth (firstInput D ha φ) x hx
  have hh : lap (axes d) (firstNumerator D ha φ) x = 0 := T.harmonic (firstInput D ha φ) x hx
  refine ⟨hc.mul hs,?_⟩
  rw [lap_mul hc hs,hh]
  unfold ballA
  simp [lap,pd_const_zero]

theorem ballB_harmonic (D : SmoothDomain d) (j : Fin d) {a : V} (ha : a ∈ D.inner)
    (R : ℝ) (φ : SmoothData d) {x : V} (hx : x ∈ D.inner) :
    solvesLaplace (fun y => Model.trans d (rightNumerator D j ha φ y * ballB D j a R y)) x := by
  let r := D.surfaceMeasure.real univ / R
  let w := secondNumerator D ha φ
  let c := r • (1 : Ops d)
  let v := fun y => coords d (y-a) * w y
  have he : (fun y => Model.trans d (rightNumerator D j ha φ y * ballB D j a R y)) =ᶠ[𝓝 x]
      fun y => c * v y := by
    filter_upwards [D.isOpen_inner.mem_nhds hx] with y hy
    rw [summand_order D j ha φ _ hy,ballB,paravector,map_smul,transpose_mul,transpose_coord,
      transpose_gamma,smul_mul_assoc,mul_assoc _ (gamma j) (gamma j),gamma_sq,mul_one,
      smul_mul_assoc]
    unfold c
    rw [smul_mul_assoc,one_mul]
  have hd := Nat.zero_lt_of_lt j.isLt
  let T := hardyExtension D hd (axes_frame d)
  have hw (y) (hy : y ∈ D.inner) : ContDiffAt ℝ 2 w y := T.smooth (pairInput D ha φ).2 y hy
  have hm := hardy_monogenic D hd (axes_frame d) (pairInput D ha φ).2
  have hl : lap (axes d) v x = 0 := radial_product (axes_frame d) D.isOpen_inner hw hm a hx
  have hv : ContDiffAt ℝ 2 v x :=
    ((coords d).contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).mul (hw x hx)
  have hc : ContDiffAt ℝ 2 (fun _ : V => c) x := contDiffAt_const
  refine ⟨(hc.mul hv).congr_of_eventuallyEq he,?_⟩
  rw [lap_congr he,lap_mul hc hv,hl]
  simp [lap,pd_const_zero]

end Szego.Geometry
