import SzegoDomain.NullAxis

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

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

open NormedSpace

def normField (F : W → Cl n) (y : W) := F y * barMap n (F y)

lemma norm_comm (hn : n ≤ 3) (F : W → Cl n) (x : W) (c : Cl n) :
    Commute (normField F x) c := symm_central hn (norm_symm (F x)) c

lemma LocalPair.norm_pd (h : LocalPair U F G) (hn : n ≤ 3) (hx : x ∈ U) (i) :
    pd (axis i) (normField F) x = normField F x * ((2:ℝ) • s (rows F G x) i) := by
  have he := pd_mul (h.f_diff hx) ((barMap n).differentiableAt.comp x (h.f_diff hx)) (axis i)
  change pd _ (normField F) x = _ at he
  rw [he,pd_map _ (h.f_diff hx),Function.comp_apply,h.recover_pd hx i,bar_mul,
    mul_assoc,← mul_assoc (F x)]
  change _ * normField F x + normField F x * _ = _
  rw [← (norm_comm hn F x (rows F G x i)).eq,← mul_add,s,real_eq,
    smul_smul,show (2:ℝ)*(1/2) = 1 by norm_num,one_smul]

def timeCoord (n : ℕ) : Space (n+1) →L[ℝ] ℝ := innerSL ℝ (axes (n+1) 0)

lemma time_axis (i : Fin (n+1)) : timeCoord n (axis i) = if i = 0 then 1 else 0 := by
  rw [timeCoord,innerSL_apply_apply,axis,orthonormal_iff_ite.mp (axes (n+1)).orthonormal]
  simp [eq_comm]

def evolve (c : Cl n) (p y : W) := exp ((timeCoord n y - timeCoord n p) • c)

lemma evolve_analytic (c : Cl n) (p y : W) : AnalyticAt ℝ (evolve c p) y := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  let L := ContinuousLinearMap.toSpanSingleton ℝ c
  have h : AnalyticAt ℝ (fun x => timeCoord n x - timeCoord n p) y :=
    ((timeCoord n).analyticAt _).fun_sub analyticAt_const
  exact (exp_analytic (𝕂 := ℝ) _).comp ((L.analyticAt _).comp h)

lemma exp_direction {A : Type} [NormedRing A] [NormedAlgebra ℝ A] [CompleteSpace A]
    (c : A) (p y : W) (i : Fin (n+1)) :
    pd (axis i) (fun z => exp ((timeCoord n z-timeCoord n p) • c)) y =
      (if i = 0 then (1:ℝ) else 0) • (exp ((timeCoord n y-timeCoord n p) • c) * c) := by
  let t := fun z => timeCoord n z - timeCoord n p
  have ht : HasFDerivAt t (timeCoord n) y := (timeCoord n).hasFDerivAt.sub_const _
  have he := (hasDerivAt_exp_smul_const (𝕂 := ℝ) c (t y)).hasFDerivAt.comp y ht
  have h := DFunLike.congr_fun he.fderiv (axis i)
  rw [ContinuousLinearMap.comp_apply,time_axis] at h
  exact h

lemma evolve_pd (c : Cl n) (p y : W) (i : Fin (n+1)) :
    pd (axis i) (evolve c p) y =
      (if i = 0 then (1:ℝ) else 0) • (evolve c p y * c) := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  exact exp_direction c p y i

def partialColumn (F : W → Cl n) (c z : Cl n) (p y : W) :=
  barMap n (F y) * (evolve c p y * z)

theorem LocalPair.exponential (h : LocalPair U F G) (hn : n ≤ 3) (hc : IsPreconnected U)
    {z : Cl n} (hz : ∀ y ∈ U, vertical F G y * vertical F G y * z = 0)
    {p : W} (hp : p ∈ U) :
    let c := -(2:ℝ) • s (rows F G p) 0
    ∀ y ∈ U, F y * partialColumn F c z p y = normField F p * z := by
  intro c
  let H := fun y => normField F y * z
  let E := evolve c p
  have hd (x) (hx : x ∈ U) : DifferentiableAt ℝ (normField F) x :=
    (h.f_diff hx).mul ((barMap n).differentiableAt.comp _ (h.f_diff hx))
  have hh (x) (hx : x ∈ U) : DifferentiableAt ℝ H x := (hd x hx).mul_const z
  have he (x) : DifferentiableAt ℝ E x := (evolve_analytic c p x).differentiableAt
  have h₁ (x) (hx : x ∈ U) (i) : pd (axis i) H x =
      normField F x * ((2:ℝ) • part F G i z x) := by
    have hl := DFunLike.congr_fun (((ContinuousLinearMap.mul ℝ (Cl n)).flip z).hasFDerivAt.comp x
      (hd x hx).hasFDerivAt).fderiv (axis i)
    change pd _ H x = pd _ (normField F) x * z at hl
    rw [hl,h.norm_pd hn hx,mul_assoc,smul_mul_assoc]
    rfl
  have h₂ (x) (hx : x ∈ U) (i) : pd (axis i) (fun y => E y * H y) x = 0 := by
    rw [pd_mul (he x) (hh x hx),h₁ x hx,show pd (axis i) E x = _ from evolve_pd c p x i]
    by_cases hi : i = 0
    · subst i
      rw [ite_eq_left rfl,one_smul,h.constant_part hn hc hz hx hp]
      change E x * c * (normField F x*z) + E x * _ = 0
      rw [mul_assoc,← mul_assoc c,← (norm_comm hn F x c).eq]
      unfold normField c part
      simp only [mul_assoc,smul_mul_assoc,neg_smul,neg_mul,mul_neg,neg_add_cancel]
    · obtain ⟨k,rfl⟩ := Fin.exists_succ_eq_of_ne_zero hi
      rw [ite_eq_right hi,zero_smul,zero_mul,h.zero_part hn hz k x hx,smul_zero,mul_zero,mul_zero,add_zero]
  intro y hy
  have hv := constant_of_axes (F := fun z => E z * H z) h.op hc
    (fun z h => (he z).mul (hh z h)) h₂ hy hp
  have ht : E p = 1 := by unfold E evolve;rw [sub_self,zero_smul,exp_zero]
  rw [ht,one_mul] at hv
  rw [partialColumn,← mul_assoc]
  change normField F y * (E y*z) = _
  rw [← mul_assoc,(norm_comm hn F y _).eq,mul_assoc]
  exact hv

end RightLow
end Para
end Szego.Geometry
