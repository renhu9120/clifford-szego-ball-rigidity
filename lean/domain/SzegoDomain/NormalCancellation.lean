import SzegoDomain.VolumeBounds

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}

def flowDerivative (s : Collar D) (F : V → Ops d) (y : V) :=
  fderivWithin ℝ F (closure D.inner) y (s.flow y)

lemma SmoothTest.flow (hf : SmoothTest D F) (s : Collar D) :
    SmoothTest D (flowDerivative s F) :=
  (ContDiffOn.fderivWithin hf (unique_closure D) (by simp :
    (∞:ℕ∞ω) + 1 ≤ ∞)).clm_apply s.flow_reg.contDiffOn

def remainderWeight (D : SmoothDomain d) (F B : V → Ops d) (y : V) := F y - D.ρ y • B y

lemma SmoothTest.remainder (hf : SmoothTest D F) (hb : SmoothTest D B) :
    SmoothTest D (remainderWeight D F B) := ContDiffOn.sub hf (D.contDiff.contDiffOn.smul hb)

lemma derivative_remainder (s : Collar D) (hf : SmoothTest D F) (hb : SmoothTest D B)
    (hx : x ∈ D.inner) (hc : |D.ρ x| ≤ s.radius) :
    pd (s.flow x) (remainderWeight D F B) x =
      pd (s.flow x) F x - (B x + D.ρ x • pd (s.flow x) B x) := by
  have hd := (D.differentiable x).hasFDerivAt
  have hf' := ((hf.reg hx).differentiableAt (by simp)).hasFDerivAt
  have hb' := ((hb.reg hx).differentiableAt (by simp)).hasFDerivAt
  unfold pd remainderWeight
  rw [(hf'.fun_sub (hd.fun_smul hb')).fderiv]
  simp only [sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
    s.flow_one hc,one_smul,add_comm]

theorem normal_cancellation (s : Collar D) (hf : SmoothTest D F) (k : ℕ) :
    ∃ B R : V → Ops d, SmoothTest D B ∧ SmoothTest D R ∧
      ∀ x ∈ D.inner, |D.ρ x| ≤ s.radius →
        pd (s.flow x) (remainderWeight D F B) x = D.ρ x ^ k • R x := by
  induction k with
  | zero =>
    refine ⟨fun _ => 0,flowDerivative s F,contDiffOn_const,hf.flow s,?_⟩
    intro y hy hc
    rw [derivative_remainder s hf (show SmoothTest D (fun _ => 0) from contDiffOn_const)
      hy hc,pow_zero,one_smul,flowDerivative,
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen_inner.mem_nhds hy) subset_closure)]
    simp [pd]
  | succ k ih =>
    obtain ⟨B,R,hb,hr,he⟩ := ih
    let c := ((k:ℝ)+1)⁻¹
    let Q := fun y => c • R y
    let J := fun y => D.ρ y^k • Q y
    have hq : SmoothTest D Q := (contDiffOn_const (c := c)).smul hr
    have hj : SmoothTest D J := (D.contDiff.pow k).contDiffOn.smul hq
    refine ⟨fun y => B y + J y,fun y => -flowDerivative s Q y,
      ContDiffOn.add hb hj,ContDiffOn.neg (hq.flow s),?_⟩
    intro y hy hc
    have eq : remainderWeight D F (fun y => B y + J y) =
        fun y => remainderWeight D F B y - (D.ρ y)^(k+1) • Q y := by
      funext z
      unfold remainderWeight J
      rw [smul_add,smul_smul,pow_succ',sub_add_eq_sub_sub]
    have hk := (D.differentiable y).hasFDerivAt.pow (k+1)
    have hq' := ((hq.reg hy).differentiableAt (by simp)).hasFDerivAt
    have h0 := (((hf.remainder hb).reg hy).differentiableAt (by simp)).hasFDerivAt
    have ht := DFunLike.congr_fun (h0.fun_sub (hk.fun_smul hq')).fderiv (s.flow y)
    rw [eq,pd,ht,sub_apply,add_apply,smul_apply,ContinuousLinearMap.smulRight_apply,
      smul_apply,s.flow_one hc,smul_eq_mul,mul_one,Nat.add_sub_cancel,nsmul_eq_mul]
    have hc' : (((k+1 : ℕ):ℝ)*D.ρ y ^ k) • Q y = D.ρ y ^ k • R y := by
      unfold Q c
      rw [smul_smul,Nat.cast_add,Nat.cast_one,mul_right_comm,
        mul_inv_cancel₀ (by positivity),one_mul]
    have he' := he y hy hc
    unfold pd at he'
    dsimp only [flowDerivative]
    rw [hc',he',
      fderivWithin_of_mem_nhds (mem_of_superset (D.isOpen_inner.mem_nhds hy) subset_closure),
      smul_neg]
    abel

end KS
end Szego.Geometry
