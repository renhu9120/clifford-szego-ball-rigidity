import SzegoDomain.ExpandingCut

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]
variable {J : Space (n+1) → Space (n+1) →L[ℝ] E} {s : ℝ}

lemma vertical (z : Z) (t : ℝ) : lineAt 0 z t = plane z + t • north n := by
  ext i
  refine Fin.cases ?_ (fun j => ?_) i
  · simp [line_coord,plane_time,north_time]
  · simp [lineAt,Fin.insertNth_zero',plane,spatial,north,axes,Fin.succ_ne_zero]
    rw [← euclideanSpaceEquiv_apply_coord,ContinuousLinearEquiv.apply_symm_apply];simp

lemma line_closed (ht : 0 ≤ t) (z : Z) : lineAt 0 z t ∈ closedUpper n := by
  change 0 ≤ lineAt 0 z t 0
  rwa [line_coord]

lemma size_vertical (ht : 0 ≤ t) (z : Z) : size (lineAt 0 z t) ≤ size (plane z) := by
  have he (x : W) : ‖move x‖^2 = 1 + 2*x 0 + ‖x‖^2 := by
    rw [move,norm_add_sq_real,north_inner,north_unit,one_pow]
  have hh : ‖plane z‖ ≤ ‖lineAt 0 z t‖ := by
    rw [vertical]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,real_inner_smul_right,real_inner_comm,north_inner,plane_time]
    nlinarith [sq_nonneg ‖t • north n‖]
  unfold size
  apply (inv_le_inv₀ (norm_pos_iff.mpr (move_ne (line_closed ht z)))
    (norm_pos_iff.mpr (move_ne (plane_mem z)))).mpr
  · apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [he,he,plane_time,line_coord]
    nlinarith [norm_nonneg (plane z)]

lemma size_tail (hx : x ∈ upper n) (ht : 0 < t) (he : 1 ≤ t*‖x‖) : size x ≤ t := by
  have hh : ‖x‖ ≤ ‖move x‖ := by
    rw [move]
    apply (sq_le_sq₀ (norm_nonneg _) (norm_nonneg _)).mp
    rw [norm_add_sq_real,north_inner,north_unit]
    nlinarith [show 0 < x 0 from hx]
  rw [size,inv_le_iff_one_le_mul₀ (norm_pos_iff.mpr (move_ne (upper_sub hx)))]
  exact he.trans (mul_le_mul_of_nonneg_left hh ht.le)

def errorTerm (c : Cut n) (s : ℝ) (v : W) (J : W → W →L[ℝ] E) (x : W) :=
  pd v (c.atScale s) x • J x v

omit [CompleteSpace E] in
lemma error_int (c : Cut n) (hs : 0 < s) (v : W)
    (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x) :
    IntegrableOn (errorTerm c s v J) (upper n) := by
  apply half_integrable (R := 2/s)
  · intro y hy
    exact ((((c.reg s).continuous_fderiv one_ne_zero).continuousAt.clm_apply
      continuousAt_const).smul ((hj _ hy).continuousAt.clm_apply continuousAt_const)).continuousWithinAt
  · intro y _ hy
    rw [errorTerm,c.grad_zero hs (Or.inr ((div_lt_iff₀' hs).mp hy)),zero_smul]

def verticalError (c : Cut n) (s : ℝ) (v : W) (J : W → W →L[ℝ] E) (z : Fin n → ℝ) :=
  ∫ t, (upper n).indicator (errorTerm c s v J) (lineAt 0 z t)

omit [CompleteSpace E] in
lemma error_fubini (c : Cut n) (hs : 0 < s) (v : W)
    (hj : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 J x) :
    Integrable (verticalError c s v J) ∧
    (∫ x in upper n, errorTerm c s v J x) = ∫ z, verticalError c s v J z := by
  have hm := (upper_open (n := n)).measurableSet
  have hh : Integrable ((upper n).indicator (errorTerm c s v J) ∘ splitLine 0)
      (volume.prod volume) := ((split_volume 0).integrable_comp_emb (split_embed 0)).mpr
    ((integrable_indicator_iff hm).mpr (error_int c hs v hj))
  refine ⟨hh.integral_prod_right,?_⟩
  rw [← integral_indicator hm,← (split_volume 0).integral_comp (split_embed 0)]
  exact integral_prod_symm _ hh


end Half
end Covariance
end Para
end Szego.Geometry
