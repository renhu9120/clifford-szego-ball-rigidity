import SzegoDomain.SecondTerm

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Pole

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model
open KS
variable {D : SmoothDomain d}

variable {a x : Space d} {F G : Space d → Ops d}

def defect (A : Ops d) (B : Fin d → Ops d) :=
  ∑ i, B i * Ring.inverse A * B i

def Obstructed (A : Ops d) (B : Fin d → Ops d) := IsUnit A ∧ defect A B ≠ 0

def jet (F : V → Ops d) (x : V) (i : Fin d) := pd (axes d i) F x

lemma mixed_constraint (hf : solvesLaplace F x) (hg : solvesLaplace G x)
    (he : ∀ᶠ y in 𝓝 x, G y * F y = 1) :
    (∑ i, jet F x i * G x * jet F x i) = 0 := by
  have h₁ := hf.1.differentiableAt (by norm_num)
  have h₂ := hg.1.differentiableAt (by norm_num)
  have hp (w : V) : F x * pd w G x = -(pd w F x * G x) := by
    have h : (fun y => F y * G y) =ᶠ[𝓝 x] (fun _ => 1) :=
      he.mono fun _ hy => reverse_inverse hy
    have e : pd w (fun y => F y * G y) x = 0 := by rw [pd,h.fderiv_eq];simp
    rw [pd_mul h₁ h₂] at e
    exact eq_neg_of_add_eq_zero_right e
  have h := congrArg (F x * ·) (mixed_zero hf hg he)
  have hn (z w : Ops d) : -z * w = -(z*w) := by ext p i;rfl
  simp only [Finset.mul_sum,← mul_assoc,hp,hn,Finset.sum_neg_distrib,mul_zero,neg_eq_zero] at h
  exact h

lemma Obstructed.lap_ne (hf : solvesLaplace F x) (h : Obstructed (F x) (jet F x)) :
    lap (axes d) (Ring.inverse ∘ F) x ≠ 0 := by
  have hi := h.1
  have hh := contDiffAt_ringInverse ℝ (n := 2) hi.unit
  rw [hi.unit_spec] at hh
  have ht : ∀ᶠ y in 𝓝 x, IsUnit (F y) :=
    hf.1.continuousAt.eventually (Units.isOpen.mem_nhds hi)
  intro hz
  exact h.2 (mixed_constraint (G := Ring.inverse ∘ F) hf ⟨hh.comp x hf.1,hz⟩
    (ht.mono fun _ hy => Ring.inverse_mul_cancel _ hy) )

lemma Obstructed.open_at {Y : Type} [TopologicalSpace Y] {A : Y → Ops d}
    {B : Y → Fin d → Ops d} {p : Y} (h : Obstructed (A p) (B p))
    (ha : ContinuousAt A p) (hb : ∀ i, ContinuousAt (fun y => B y i) p) :
    ∀ᶠ y in 𝓝 p, Obstructed (A y) (B y) := by
  have hi := contDiffAt_ringInverse ℝ (n := 1) h.1.unit
  rw [h.1.unit_spec] at hi
  have he : ContinuousAt (fun y => defect (A y) (B y)) p :=
    tendsto_finsetSum _ fun i _ => ((hb i).mul (hi.continuousAt.comp ha)).mul (hb i)
  exact (ha.eventually (Units.isOpen.mem_nhds h.1)).and (he.eventually (isOpen_ne_fun
    continuous_id continuous_const |>.mem_nhds h.2))

lemma Obstructed.unscale {A Q : Ops d} {B : Fin d → Ops d} {s t : ℝ}
    (hs : s ≠ 0) (hq : Q * Q = 1)
    (h : Obstructed (s • (A * Q)) (fun i => t • (B i * Q))) :
    Obstructed A B := by
  let W := s • (A * Q)
  have hu : IsUnit W := h.1
  have hi : IsUnit A := by
    have hz : A * (s • (Q * Ring.inverse W)) = 1 := by
      rw [mul_smul_comm,← mul_assoc,← smul_mul_assoc]
      exact Ring.mul_inverse_cancel W hu
    exact (inverse_pair hz).1
  have hw : Ring.inverse W = s⁻¹ • (Q * Ring.inverse A) := by
    apply hu.mul_right_inj.mp
    rw [Ring.mul_inverse_cancel W hu]
    unfold W
    rw [smul_mul_assoc,mul_smul_comm,smul_smul,mul_inv_cancel₀ hs,one_smul,
      mul_assoc,← mul_assoc Q Q,hq,one_mul,Ring.mul_inverse_cancel _ hi]
  have he (i : Fin d) :
      (t • (B i * Q)) * Ring.inverse W * (t • (B i * Q)) =
      (t*s⁻¹*t) • (B i * Ring.inverse A * B i * Q) := by
    rw [hw]
    simp only [smul_mul_assoc,mul_smul_comm,smul_smul,mul_assoc,← mul_assoc Q Q,hq,one_mul]
  refine ⟨hi,fun hz => h.2 ?_⟩
  change (∑ i, (t • (B i * Q)) * Ring.inverse W * (t • (B i * Q))) = 0
  simp_rw [he,← Finset.smul_sum,← Finset.sum_mul]
  rw [show (∑ i, B i * Ring.inverse A * B i) = 0 from hz,zero_mul,smul_zero]

end Szego.Geometry.Pole
