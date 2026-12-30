import SzegoDomain.CayleyMaximal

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

namespace Half
local notation "Z" => Fin n → ℝ
variable {y : Space (n+1)} {t : ℝ}

variable {g : (Fin n → ℝ) → Cl n}

variable {z : Fin n → ℝ} {r : ℝ}

def Trace (s : Side) (r : ℝ) (G : W → Cl n) (φ : (Fin n → ℝ) → Cl n) : Prop :=
  (∀ x ∈ upper n, ContDiffAt ℝ 1 G x ∧ equation s G x) ∧
  (∃ u : (Fin n → ℝ) → ℝ, MemLp u 2 ∧ ∀ᵐ z, ∀ x, Cone r z x → ‖G x‖ ≤ u z) ∧
  ∀ᵐ z, Tendsto G (approach r z) (𝓝 (φ z))

def field (s : Side) (f : W → Cl n) : W → Cl n :=
  match s with
  | .left => pullL f
  | .right => pullR f

lemma pullR_chain (hx : x ∈ closedUpper n) (hf : ContDiffAt ℝ 1 f (cayley x)) :
    DR (pullR f) x = weight x • (DR f (cayley x) * barMap n (factor x)) := by
  change ContDiffAt ℝ 1 f (inversion (move x)) at hf
  have hd : DifferentiableAt ℝ (kelvinR f) (move x) :=
    ((hf.differentiableAt one_ne_zero).comp _ (inversion_deriv (move_ne hx)).differentiableAt).mul
      ((invFactor_reg (move_ne hx)).differentiableAt (by simp)).neg
  have he : fderiv ℝ (pullR f) x = fderiv ℝ (kelvinR f) (move x) := by
    rw [pullR,(hd.hasFDerivAt.comp x (move_deriv x)).fderiv,ContinuousLinearMap.comp_id]
  have hh : DR (pullR f) x = DR (kelvinR f) (move x) := by simp only [DR,rightD,pd,he]
  exact hh.trans (kelvin_chain (move_time_pos hx) (hf.differentiableAt one_ne_zero)).2

lemma field_reg (s : Side) (hx : x ∈ closedUpper n) (hf : ContDiffAt ℝ 1 f (cayley x)) :
    ContDiffAt ℝ 1 (field s f) x := by
  have hu := hf.comp x (cayley_reg hx)
  cases s with
  | left => exact (factor_reg hx).mul hu
  | right => exact hu.mul (factor_reg hx).neg

lemma field_eq (s : Side) (hx : x ∈ closedUpper n) (hf : ContDiffAt ℝ 1 f (cayley x))
    (he : equation s f (cayley x)) : equation s (field s f) x := by
  cases s with
  | left =>
    change DL (pullL f) x = 0
    rw [pullL_chain hx hf,show DL f (cayley x) = 0 from he,mul_zero,smul_zero]
  | right =>
    change DR (pullR f) x = 0
    rw [pullR_chain hx hf,show DR f (cayley x) = 0 from he,zero_mul,smul_zero]

def factorCost (n : ℕ) := ‖(barMap n).comp (regPara n)‖

lemma factor_bound (hx : x ∈ closedUpper n) : ‖factor x‖ ≤ factorCost n * size x^n := by
  have ht := norm_pos_iff.mpr (move_ne hx)
  have he := ((barMap n).comp (regPara n)).le_opNorm (move x)
  rw [factor,invFactor,norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left he (by positivity)).trans_eq ?_
  rw [size,inv_pow,pow_succ,factorCost]
  field_simp

lemma field_bound (s : Side) (hx : x ∈ closedUpper n) (f : W → Cl n) :
    ‖field s f x‖ ≤ factorCost n * (size x^n * ‖f (cayley x)‖) := by
  rw [← mul_assoc]
  refine le_trans ?_ (mul_le_mul_of_nonneg_right (factor_bound hx) (norm_nonneg _))
  cases s with
  | left => exact norm_mul_le _ _
  | right =>
    change ‖f (cayley x) * -factor x‖ ≤ _
    rw [mul_neg,norm_neg,mul_comm];exact norm_mul_le _ _

theorem to_half (hn : 0 < n) (hr : 1 < r) {s : Side} {φ : W → Cl n}
    (hm : MemLp φ 2 (target n).surfaceMeasure) (hp : CliffordPair s (target n) f φ) :
    Trace s r (field s f) (transport s φ) := by
  have hh := hardy_trace_all (by omega : 2 ≤ n+1) (u := ((encode n).comp_memLp' hm).toLp _)
    ((encode n).comp_memLp' hm).coeFn_toLp.symm hp (show 1 < 4*r by linarith)
  refine ⟨?_,?_,?_⟩
  · intro y hy
    obtain ⟨h₁,h₂⟩ := hp.1 _ (cayley_into hy)
    exact ⟨field_reg s (upper_sub hy) h₁,field_eq s (upper_sub hy) h₁ h₂⟩
  · obtain ⟨v,hv,hb⟩ := size_bound hn hr (maximal_iff.mp hh.2.1)
    refine ⟨_,hv.const_mul (factorCost n),hb.mono fun z hz x hx => ?_⟩
    exact (field_bound s (upper_sub hx.1) f).trans
      (mul_le_mul_of_nonneg_left (hz _ hx) (norm_nonneg _))
  · filter_upwards [cayley_ae hn hh.2.2] with z hz
    have ht := hz.comp (cone_approach hr z)
    have hu : Tendsto factor (approach r z) (𝓝 (mult z)) :=
      (factor_reg (plane_mem z)).continuousAt.tendsto.mono_left nhdsWithin_le_nhds
    cases s with
    | left => exact hu.mul ht
    | right => exact ht.mul hu.neg


end Half
end Covariance
end Para
end Szego.Geometry
