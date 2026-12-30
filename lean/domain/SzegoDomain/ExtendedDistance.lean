import SzegoDomain.SimilarityLift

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

variable {T : Space (n+1) → Space (n+1)}

variable {o : Space (n+1)} {t : ℝ} {R : Space (n+1) ≃ₗᵢ[ℝ] Space (n+1)}

variable {F G : Option (Space (n+1)) → Option (Space (n+1))}

/-- The symbol none represents the point at infinity. -/
def gap : Option W → Option W → ℝ
  | none, none => 0
  | some x, some y => ‖x-y‖
  | _, _ => 1

def Balanced (F : Option W → Option W) :=
  Function.Bijective F ∧ ∃ k : Option W → ℝ, (∀ x, 0 < k x) ∧
    ∀ x y, gap (F x) (F y) = k x * k y * gap x y

lemma Balanced.comp (g : Balanced G) (f : Balanced F) : Balanced (G ∘ F) := by
  obtain ⟨a,k,hk,he⟩ := f
  obtain ⟨b,l,hl,hu⟩ := g
  refine ⟨b.comp a,fun x => l (F x)*k x,fun x => mul_pos (hl _) (hk _),fun x y => ?_⟩
  simp only [Function.comp_apply,hu,he]
  ring

theorem balanced_sim (o : W) (ht : 0 < t) (R : W ≃ₗᵢ[ℝ] W) :
    Balanced (Option.map (similarity o t R)) := by
  let k : Option W → ℝ := fun z => match z with
    | none => (Real.sqrt t)⁻¹
    | some _ => Real.sqrt t
  have hp := Real.sqrt_pos.2 ht
  refine ⟨?_,k,?_,?_⟩
  · have he : Function.LeftInverse (Option.map (revSim o t R)) (Option.map (similarity o t R)) ∧
        Function.RightInverse (Option.map (revSim o t R)) (Option.map (similarity o t R)) := by
      constructor
      · intro y;cases y <;> simp [rev_left ht]
      · intro y;cases y <;> simp [rev_right ht]
    exact ⟨he.1.injective,he.2.surjective⟩
  · intro x;cases x <;> simp only [k] <;> positivity
  · rintro (_|x) (_|y) <;> simp only [Option.map_none,Option.map_some,k,gap,
      mul_zero,mul_one,inv_mul_cancel₀ hp.ne',mul_inv_cancel₀ hp.ne',Real.mul_self_sqrt ht.le]
    rw [similarity,similarity,add_sub_add_left_eq_sub,← smul_sub,← map_sub,norm_smul,
      Real.norm_of_nonneg ht.le,LinearIsometryEquiv.norm_map]

lemma inversion_length (hx : x ≠ 0) : ‖inversion x‖ = ‖x‖⁻¹ := by
  have hp := norm_pos_iff.mpr hx
  rw [inversion,norm_smul,Real.norm_of_nonneg (by positivity),LinearIsometryEquiv.norm_map]
  field_simp

lemma inversion_gap {y : W} (hx : x ≠ 0) (hy : y ≠ 0) :
    ‖inversion x-inversion y‖ = ‖x‖⁻¹ * ‖y‖⁻¹ * ‖x-y‖ := by
  have hp := norm_pos_iff.mpr hx
  have hq := norm_pos_iff.mpr hy
  apply (sq_eq_sq₀ (by positivity) (by positivity)).mp
  rw [norm_sub_sq_real,inversion_length hx,inversion_length hy,inversion,inversion,
    real_inner_smul_left,real_inner_smul_right,LinearIsometryEquiv.inner_map_map,
    mul_pow,norm_sub_sq_real]
  field_simp
  ring

def invertExt : Option W → Option W
  | none => some 0
  | some y => if y = 0 then none else some (inversion y)

lemma invert_twice (z : Option W) : invertExt (invertExt z) = z := by
  rcases z with _|y
  · simp [invertExt]
  by_cases hy : y = 0
  · simp [hy,invertExt]
  have hn : inversion y ≠ 0 := norm_ne_zero_iff.mp (by
    rw [inversion_length hy];exact inv_ne_zero (norm_ne_zero_iff.mpr hy))
  simp [invertExt,hy,hn,inversion_involution]

theorem balanced_inv : Balanced (invertExt (n := n)) := by
  let k : Option W → ℝ := fun z => match z with
    | none => 1
    | some y => if y = 0 then 1 else ‖y‖⁻¹
  refine ⟨(show Function.Involutive (invertExt (n := n)) from invert_twice).bijective,k,?_,?_⟩
  · rintro (_|y)
    · exact one_pos
    by_cases hy : y = 0
    · simp [k,hy]
    simp [k,hy,norm_pos_iff]
  · rintro (_|y) (_|z)
    · simp [invertExt,gap,k]
    · by_cases hz : z = 0
      · simp [invertExt,gap,k,hz]
      simp [invertExt,gap,k,hz,inversion_length hz]
    · by_cases hy : y = 0
      · simp [invertExt,gap,k,hy]
      simp [invertExt,gap,k,hy,inversion_length hy]
    · by_cases hy : y = 0 <;> by_cases hz : z = 0
      · simp [invertExt,gap,k,hy,hz]
      · simp [invertExt,gap,k,hy,hz]
      · simp [invertExt,gap,k,hy,hz]
      · simp [invertExt,gap,k,hy,hz,inversion_gap hy hz]


end Covariance
end Para
end Szego.Geometry
