import SzegoDomain.MirrorEnergy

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
variable {p y : Space d} {r t : ℝ}

lemma ratio_square (hd : 2 ≤ d) {j : ℕ} (hj : d-1 ≤ j) (h : Near D a p)
    (hy : y ∈ D.boundary) :
    ((‖a-p‖/‖y-a‖)^j)^2 ≤ (3:ℝ)^d * ‖a-p‖^(d-1) * approxKernel ‖a-p‖ p y := by
  obtain ⟨hm,hw,_⟩ := near_geometry h hy
  have ht := h.pos
  have hp := ht.trans_le hm
  rw [← pow_mul]
  refine (pow_le_pow_of_le_one (by positivity) ((div_le_one hp).mpr hm)
    (by omega : d ≤ j*2)).trans ?_
  rw [div_pow,approxKernel,← mul_div_assoc,mul_assoc,← pow_succ,Nat.sub_add_cancel (by omega : 0 < d)]
  rw [div_le_div_iff₀ (by positivity) (by positivity)]
  have he := pow_le_pow_left₀ (by positivity : 0 ≤ ‖a-p‖+‖p-y‖)
    (by linarith : ‖a-p‖+‖p-y‖ ≤ 3*‖y-a‖) d
  rw [mul_pow] at he
  exact (mul_le_mul_of_nonneg_left he (by positivity : 0 ≤ ‖a-p‖^d)).trans_eq (by ring)

lemma young_scaled {t A b u m : ℝ} (ht : 0 < t) (hm : 0 < m) (hs : u^2 ≤ A*b*m) (v : ℝ) :
    u*v ≤ Real.sqrt t * m + A/Real.sqrt t * (b*v^2) := by
  have hp := Real.sqrt_pos.mpr ht
  apply le_of_mul_le_mul_left _ hp
  have he : Real.sqrt t * (Real.sqrt t * m + A/Real.sqrt t * (b*v^2)) =
      Real.sqrt t^2*m + A*b*v^2 := by field_simp
  rw [he]
  have h₁ := mul_le_mul_of_nonneg_right hs (sq_nonneg v)
  have h₂ := sq_nonneg (Real.sqrt t*m - u*v)
  apply le_of_mul_le_mul_left _ hm
  nlinarith [sq_nonneg (Real.sqrt t*m),sq_nonneg (u*v)]

def evalConstant (d j : ℕ) (A : ℝ) := (2^j*A*‖coords d‖)^2 * 3^d

lemma eval_point (hd : 2 ≤ d) {j : ℕ} (hj : d-1 ≤ j) (h : Near D a p)
    (hy : y ∈ D.boundary) {A : ℝ} (hA : 0 ≤ A)
    {K : Ops d} (hk : ‖K‖ ≤ A/‖y-a‖^j) (v : Ops d) :
    ‖(2*‖a-p‖)^j • (K*(normalMatrix D y*v))‖ ≤
      Real.sqrt ‖a-p‖ * approxKernel ‖a-p‖ p y +
      evalConstant d j A/Real.sqrt ‖a-p‖ * (‖a-p‖^(d-1)*‖v‖^2) := by
  have ht := h.pos
  have hp := ht.trans_le (near_geometry h hy).1
  have hn : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have he := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at he
  let b := (2:ℝ)^j*A*‖coords d‖
  have hs : (b*(‖a-p‖/‖y-a‖)^j)^2 ≤
      evalConstant d j A * ‖a-p‖^(d-1) * approxKernel ‖a-p‖ p y := by
    rw [mul_pow]
    exact (mul_le_mul_of_nonneg_left (ratio_square hd hj h hy) (sq_nonneg b)).trans_eq
      (by unfold b evalConstant;ring)
  refine le_trans ?_ (young_scaled ht (by unfold approxKernel;positivity) hs ‖v‖)
  rw [norm_smul,Real.norm_of_nonneg (by positivity)]
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul hk ((norm_mul_le _ _).trans (mul_le_mul_of_nonneg_right hn (norm_nonneg _)))
      (norm_nonneg _) (by positivity))) (by positivity)).trans_eq ?_
  unfold b
  rw [div_pow,mul_pow]
  ring

end Szego.Geometry.Pole
