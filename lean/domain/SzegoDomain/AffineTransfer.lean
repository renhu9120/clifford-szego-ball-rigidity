import SzegoDomain.AffineSmooth

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


lemma HardyField.realize (hn : 0 < n) (h : HardyField side D F) :
    ∃ w : traceSpace D (coords (n+1)), EqOn (hardyField D (coords (n+1)) w)
      (toLeft side n ∘ F) D.inner := by
  obtain ⟨φ,hm,hp⟩ := h
  have hv := (toLeft side n).comp_memLp' hm
  obtain ⟨hh,he⟩ := (hp.encode_pair hv.coeFn_toLp).recover (by omega)
  exact ⟨⟨_,hh⟩,he⟩

lemma matrix_product (C : W → Ops (n+1)) (h : Multiplies D C)
    (hn : 0 < n) (hf : HardyField side D F) (hx : x ∈ D.inner) :
    solvesLaplace (fun y => C y * toLeft side n (F y)) x := by
  obtain ⟨w,hw⟩ := hf.realize hn
  have hh : (fun y => C y * hardyField D (coords (n+1)) w y) =ᶠ[𝓝 x]
      (fun y => C y * toLeft side n (F y)) :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => congrArg (C _ * ·) (hw hy)
  let T := hardyExtension D (Nat.succ_pos n) (axes_frame _)
  exact solves_congr hh ⟨(h x hx).1.mul (T.smooth w x hx),(h x hx).2 w⟩

lemma left_products (hn : 0 < n) (h : Multiplies D (encode n ∘ A)) :
    LeftProducts D A := by
  intro F hf x hx
  refine (solves_transfer ?_).mpr (matrix_product _ h hn hf hx)
  exact Eventually.of_forall fun y => encode_mul (A y) (F y)

def strip (n : ℕ) : Ops (n+1) →L[ℝ] Cl n :=
  (decode n).comp ((Model.trans (n+1)).comp
    ((ContinuousLinearMap.mul ℝ (Ops (n+1))).flip (gamma 0)))

lemma strip_right (u : Cl n) : strip n (multiplierRight n u) = u := by
  simp only [strip,multiplierRight,ContinuousLinearMap.comp_apply,ContinuousLinearMap.flip_apply,
    ContinuousLinearMap.mul_apply']
  rw [mul_assoc,gamma_sq,mul_one,transpose_twice,decode_encode]

lemma multiply_right (u v : Cl n) : multiplierRight n (u*v) =
    multiplierRight n v * toLeft .right n u := by
  change Model.trans _ (encode n (u*v)) * gamma 0 =
    Model.trans _ (encode n v) * gamma 0 * rotate 0 (encode n u)
  rw [encode_mul,transpose_mul,rotate_apply]
  simp only [mul_assoc,← mul_assoc (gamma 0) (gamma 0),gamma_sq,one_mul]

lemma right_products (hn : 0 < n) (h : Multiplies D (multiplierRight n ∘ B)) :
    RightProducts D B := by
  intro F hf x hx
  have he := solves_map (strip n) (matrix_product _ h hn hf hx)
  simpa only [Function.comp_def,← multiply_right,strip_right] using he


end Szego.Geometry.Para.Affine
