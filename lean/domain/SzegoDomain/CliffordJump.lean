import SzegoDomain.CauchyProjection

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

open NT Variation
variable {φ F : Space (n+1) → Cl n}

open Jump Covariance
variable {s : Side} {p x : Space (n+1)} {r : ℝ} {u : OperatorWall D}

def fundamentalKernel (z : W) :=
  (sphereArea (n+1))⁻¹ • invFactor z

def cauchyProduct (s : Side) (D : SmoothDomain (n+1)) (φ : W → Cl n) (x y : W) :=
  match s with
  | .left => fundamentalKernel (y-x) * normalCl D y * φ y
  | .right => φ y * normalCl D y * fundamentalKernel (y-x)

def cauchyValue (s : Side) (D : SmoothDomain (n+1)) (φ : W → Cl n) (x : W) :=
  ∫ y, cauchyProduct s D φ x y ∂D.surfaceMeasure

def truncation (s : Side) (D : SmoothDomain (n+1)) (φ : W → Cl n) (p : W) (r : ℝ) :=
  ∫ y in away p r, cauchyProduct s D φ p y ∂D.surfaceMeasure

lemma para_normal_image (s : Side) (v : W) : toLeft s n (regPara n v) =
    gamma 0 * coords (n+1) v := by
  rw [regPara_eq]
  cases s with
  | left => exact represent_para _
  | right => simpa only [one_smul] using toLeft_pos v 1

lemma product_image (s : Side) (D : SmoothDomain (n+1)) (φ : W → Cl n) (x y : W) :
    toLeft s n (cauchyProduct s D φ x y) = (sphereArea (n+1))⁻¹ •
      (leftKernel D x y * toLeft s n (φ y)) := by
  have he : toLeft s n (cauchyProduct s D φ x y) =
      (toLeft s n (fundamentalKernel (y-x)) * toLeft s n (normalCl D y)) * toLeft s n (φ y) := by
    cases s with
    | left => simp only [toLeft,encode_mul,cauchyProduct]
    | right => rw [cauchyProduct,toLeft_mul,toLeft_mul,mul_assoc]
  rw [he,fundamentalKernel,map_smul,invFactor_lift,normalCl,para_normal_image,
    smul_mul_assoc,smul_mul_assoc,mul_assoc _ (gamma 0),← mul_assoc (gamma 0) (gamma 0),
    gamma_sq,one_mul,leftKernel,normalMatrix,cauchy,sub_zero,cauchy]

lemma cutoff_actual (he : Coordinates s D u φ) (hr : 0 < r) (p : W) :
    fromLeft s n (cutLeft D r u p) = truncation s D φ p r := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hi := left_int (D := D) hr ((Lp.memLp u).integrable (by norm_num)) p
  rw [cutLeft,map_smul,← (fromLeft s n).integral_comp_comm hi.integrable,← integral_smul]
  apply integral_congr_ae
  filter_upwards [ae_restrict_of_ae he] with y hy
  rw [hy,Function.comp_apply,← map_smul,← leftKernel,← product_image,from_to]

lemma cauchy_actual (he : Coordinates s D u φ) (hx : x ∈ D.inner) :
    fromLeft s n (cauchyAt D u x) = cauchyValue s D φ x := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hi := raw_integrable D u (show x ∉ D.boundary from (show D.ρ x < 0 from hx).ne)
  rw [cauchyAt,rawCauchy,map_smul,← (fromLeft s n).integral_comp_comm hi,← integral_smul]
  apply integral_congr_ae
  filter_upwards [he] with y hy
  rw [hy,Function.comp_apply,← map_smul,← leftKernel,← product_image,from_to]

theorem plemelj_formula (hd : 2 ≤ n+1) (s : Side) (hm : MemLp φ 2 D.surfaceMeasure) :
    ∃ C : W → Cl n, MemLp C 2 D.surfaceMeasure ∧
      ∀ᵐ p ∂D.surfaceMeasure,
        Tendsto (truncation s D φ p) (𝓝[>] 0) (𝓝 (C p - (1/2:ℝ) • φ p)) ∧
        ∀ a : ℝ, 1 < a → Tendsto (cauchyValue s D φ) (coneFilter D p a) (𝓝 (C p)) := by
  obtain ⟨u,hu⟩ := all_coordinates s hm
  refine ⟨_,(fromLeft s n).comp_memLp (Jump.interior D hd u),?_⟩
  filter_upwards [jump_ae hd u,nt_jump hd u,hu] with p hp hl he
  constructor
  · have ht := (((fromLeft s n).continuous.tendsto _).comp hp).sub
      (tendsto_const_nhds (x := (1/2:ℝ) • φ p))
    refine ht.congr' ?_
    filter_upwards [self_mem_nhdsWithin] with t ht'
    simp only [Function.comp_apply,jumpLeft,map_add,map_smul,he,from_to,add_sub_cancel_left]
    exact cutoff_actual hu ht' p
  · intro a ha
    refine (((fromLeft s n).continuous.tendsto _).comp (hl a ha)).congr' ?_
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact cauchy_actual hu hy.1


end Para
end Szego.Geometry
