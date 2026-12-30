import SzegoDomain.FixedDirichlet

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

open NT

def maximalNorm (D : SmoothDomain d) (r : ℝ) {E : Type} [NormedAddCommGroup E]
    (F : V → E) := Real.sqrt (∫ y, ((coneSup D r F y).toReal)^2 ∂D.surfaceMeasure)

def dataNorm (D : SmoothDomain (n+1)) (φ : SquareData D) :=
  Real.sqrt (∫ y, ‖φ.val y‖^2 ∂D.surfaceMeasure)

lemma maximal_majorant {E : Type} [NormedAddCommGroup E] {Ω : SmoothDomain d}
    {r : ℝ} {F : V → E} {g : V → ℝ} (hg : MemLp g 2 Ω.surfaceMeasure)
    (he : ∀ᵐ p ∂Ω.surfaceMeasure, ∀ x, InCone Ω r p x → ‖F x‖ ≤ g p) :
    maximalNorm Ω r F ≤ Real.sqrt (∫ y, g y^2 ∂Ω.surfaceMeasure) := by
  have hm : MaximalL2 Ω r F := maximal_iff.mpr ⟨g,hg,he⟩
  apply Real.sqrt_le_sqrt
  apply integral_mono_ae hm.2.integrable_sq hg.integrable_sq
  filter_upwards [he] with p hp
  have hb : coneSup Ω r F p ≤ ENNReal.ofReal |g p| :=
    iSup_le fun x => iSup_le fun hx => ENNReal.ofReal_le_ofReal
      ((hp x hx).trans (le_abs_self _))
  have h := ENNReal.toReal_mono ENNReal.ofReal_ne_top hb
  rw [ENNReal.toReal_ofReal (abs_nonneg _)] at h
  exact (pow_le_pow_left₀ ENNReal.toReal_nonneg h 2).trans_eq (sq_abs _)

lemma maximal_of_hardy {r : ℝ} (hr : 1 < r) (hd : 0 < d)
    (Ω : SmoothDomain d) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {E : Type} [NormedAddCommGroup E] (h : traceSpace Ω (coords d))
      (F : V → E) (L : ℝ), 0 ≤ L →
      (∀ x ∈ Ω.inner, ‖F x‖ ≤ L * ‖hardyField Ω (coords d) h x‖) →
      maximalNorm Ω r F ≤ C*L*‖h.val‖ := by
  obtain ⟨C,hC,hb⟩ := cone_maximal Ω hd hr
  refine ⟨Real.sqrt C,by positivity,?_⟩
  intro E _ h F L hL he
  obtain ⟨g,hg,h0,hi,hm⟩ := hb h
  rw [wall_energy] at hi
  have h1 : ∀ᵐ p ∂Ω.surfaceMeasure, ∀ x, InCone Ω r p x → ‖F x‖ ≤ L*g p :=
    hm.mono fun _ hp x hx => (he x hx.1).trans (mul_le_mul_of_nonneg_left (hp x hx) hL)
  refine (maximal_majorant (hg.const_mul L) h1).trans ?_
  rw [Real.sqrt_le_iff]
  refine ⟨by positivity,?_⟩
  simp_rw [mul_pow]
  rw [integral_const_mul,Real.sq_sqrt hC]
  exact (mul_le_mul_of_nonneg_left hi (sq_nonneg L)).trans_eq (by ring)

lemma weight_norm (hd : 2 ≤ n+1) (ha : a ∈ D.inner) :
    ∃ M : ℝ, 0 ≤ M ∧ ∀ φ : SquareData D, ‖squareWeight hd ha φ‖ ≤ M*dataNorm D φ := by
  obtain ⟨A,hA⟩ := KS.kernel_bounded D hd ha
  refine ⟨|A|,abs_nonneg _,fun φ => ?_⟩
  have h : (∫ y, ‖squareWeight hd ha φ y‖^2 ∂D.surfaceMeasure) ≤
      ∫ y, |A|^2 * ‖φ.val y‖^2 ∂D.surfaceMeasure := by
    apply integral_mono_ae (Lp.memLp (squareWeight hd ha φ)).norm.integrable_sq
      (φ.property.norm.integrable_sq.const_mul _)
    filter_upwards [squareWeight_ae hd ha φ,hA] with y hy ht
    rw [hy,← mul_pow]
    apply pow_le_pow_left₀ (norm_nonneg _)
    exact (norm_mul_le _ _).trans
      (mul_le_mul_of_nonneg_right (ht.trans (le_abs_self _)) (norm_nonneg (φ.val y)))
  rw [wall_energy,integral_const_mul] at h
  unfold dataNorm
  have hl := Real.sqrt_le_sqrt h
  rwa [Real.sqrt_sq (norm_nonneg _),Real.sqrt_mul (sq_nonneg _),Real.sqrt_sq (abs_nonneg _)] at hl

end Para
end Szego.Geometry
