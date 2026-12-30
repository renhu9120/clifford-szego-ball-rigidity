import Szego.Frame

/-! The Clifford test uses actual Fréchet derivatives on a real normed space.
`b` specializes to the Cartesian unit vectors. -/
noncomputable section
open Finset
namespace Szego

variable {d : ℕ} {E A : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]
  [NormedRing A] [NormedAlgebra ℝ A]

section Rules
variable {V : Type*} [NormedAddCommGroup V] [NormedSpace ℝ V] {x : E}

lemma pd_differentiable {f : E → V} (hf : ContDiffAt ℝ 2 f x) (v : E) :
    DifferentiableAt ℝ (pd v f) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  exact (h.differentiableAt (by norm_num)).clm_apply (differentiableAt_const v)

lemma pd_comm {f : E → V} (hf : ContDiffAt ℝ 2 f x) (v w : E) :
    pd v (pd w f) x = pd w (pd v f) x := by
  have h : ContDiffAt ℝ 1 (fderiv ℝ f) x := hf.fderiv_right (by norm_num)
  have dh := (h.differentiableAt (by norm_num)).hasFDerivAt
  have hsym := hf.isSymmSndFDerivAt (by rw [minSmoothness_of_isRCLikeNormedField])
  unfold pd
  rw [(dh.clm_apply (hasFDerivAt_const w x)).fderiv,
      (dh.clm_apply (hasFDerivAt_const v x)).fderiv]
  simpa using hsym.eq v w

lemma pd_mul {f g : E → A} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    pd v (fun y => f y * g y) x = pd v f x * g x + f x * pd v g x := by
  unfold pd
  rw [fderiv_fun_mul' hf hg]
  simp [add_comm]

lemma pd_sum {f : Fin d → E → V} (hf : ∀ i, DifferentiableAt ℝ (f i) x) (v : E) :
    pd v (fun y => ∑ i, f i y) x = ∑ i, pd v (f i) x := by
  unfold pd
  rw [fderiv_fun_sum (fun i _ => hf i), ContinuousLinearMap.sum_apply]

lemma pd_smul {f : E → ℝ} {g : E → V} (hf : DifferentiableAt ℝ f x)
    (hg : DifferentiableAt ℝ g x) (v : E) :
    pd v (fun y => f y • g y) x = pd v f x • g x + f x • pd v g x := by
  unfold pd
  rw [fderiv_fun_smul hf hg]
  simp [add_comm]

end Rules

variable {b : Fin d → E} {X : E →L[ℝ] A} {a x : E} {v : E → ℝ}

/-- Right monogenic adjoint of the harmonic test in Theorem 3.2. -/
def probe (b : Fin d → E) (X : E →L[ℝ] A) (a : E) (v : E → ℝ) (x : E) :=
  ((d : ℝ) - 2) • (v x • (1 : A)) +
  ∑ j, pd (b j) v x • (X (x-a) * X (b j))

@[simp] theorem probe_at (b : Fin d → E) (X : E →L[ℝ] A) (v : E → ℝ) (a : E) :
    probe b X a v a = ((d : ℝ) - 2) • (v a • (1 : A)) := by simp [probe]

lemma probeDiff (hv : ContDiffAt ℝ 2 v x) (a : E) (b : Fin d → E) (X : E →L[ℝ] A) :
    ContDiffAt ℝ 1 (probe b X a v) x := by
  have h : ContDiffAt ℝ 1 v x := hv.of_le (by norm_num)
  have hp (j) : ContDiffAt ℝ 1 (pd (b j) v) x :=
    (show ContDiffAt ℝ 1 (fderiv ℝ v) x from hv.fderiv_right (by norm_num)).clm_apply
      (contDiffAt_const (c := b j))
  exact ((contDiffAt_const (c := (d : ℝ)-2)).smul (h.smul (contDiffAt_const (c := (1:A))))).add
    (ContDiffAt.sum (f := fun j y => pd (b j) v y • (X (y-a) * X (b j))) fun j _ => (hp j).smul
      ((X.contDiff.contDiffAt.comp x (contDiffAt_id.sub contDiffAt_const)).mul contDiffAt_const))

theorem probe_monogenic (h : Frame b X) (hv : ContDiffAt ℝ 2 v x)
    (hz : lap b v x = 0) (a : E) : rightD b (X ∘ b) (probe b X a v) x = 0 := by
  let g := fun j y => X (y-a) * X (b j)
  have hd : HasFDerivAt (fun y => X (y-a)) X x := by
    simpa only [ContinuousLinearMap.comp_id, Function.comp_def, id_eq] using (X.hasFDerivAt.comp x ((hasFDerivAt_id (𝕜 := ℝ) x).sub_const a))
  have hg (j : Fin d) : DifferentiableAt ℝ (g j) x :=
    hd.differentiableAt.mul (differentiableAt_const _)
  have dg (i j : Fin d) : pd (b i) (g j) x = X (b i) * X (b j) := by
    unfold g
    rw [pd_mul hd.differentiableAt (differentiableAt_const _)]
    unfold pd
    rw [hd.fderiv]
    simp
  have hvd := hv.differentiableAt (by norm_num)
  have hf (j : Fin d) : DifferentiableAt ℝ (fun y => pd (b j) v y • g j y) x := (pd_differentiable hv (b j)).smul (hg j)
  let u := fun i => pd (b i) v x
  let H := fun i j => pd (b i) (pd (b j) v) x
  have dp (i : Fin d) : pd (b i) (probe b X a v) x =
      ((d : ℝ) - 2) • (u i • (1 : A)) +
      ∑ j, (H i j • (X (x-a) * X (b j)) + u j • (X (b i) * X (b j))) := by
    have he : DifferentiableAt ℝ (fun y => ((d : ℝ)-2) • (v y • (1 : A))) x := (hvd.smul (differentiableAt_const (1 : A))).const_smul ((d : ℝ)-2)
    have hsum := DifferentiableAt.fun_sum (u := Finset.univ) (fun j _ => hf j)
    change fderiv ℝ (fun y => ((d : ℝ)-2) • (v y • (1 : A)) + ∑ j, pd (b j) v y • g j y) x (b i) = _
    rw [fderiv_fun_add he hsum, ContinuousLinearMap.add_apply]
    congr 1
    · simp [fderiv_fun_const_smul, hvd, fderiv_fun_smul, fderiv_const_apply, u, pd]
    · rw [fderiv_fun_sum (fun j _ => hf j), ContinuousLinearMap.sum_apply]
      refine sum_congr rfl fun j _ => ?_
      exact (pd_smul (pd_differentiable hv (b j)) (hg j) (b i)).trans (by rw [dg])
  unfold rightD
  simp_rw [dp, Function.comp_apply]
  exact test_cancellation h u H (X (x-a)) (fun i j => pd_comm hv _ _) hz

end Szego
