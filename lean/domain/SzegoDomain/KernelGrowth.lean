import SzegoDomain.DerivativeKernel

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

def Near (D : SmoothDomain d) (x p : V) := x ∈ D.inner ∧ p ∈ D.boundary ∧
  ∀ y ∈ D.boundary, ‖x-p‖ ≤ ‖x-y‖

lemma nearest (D : SmoothDomain d) (hd : 0 < d) {x : V} (hx : x ∈ D.inner) :
    ∃ p, Near D x p := by
  obtain ⟨p,hp,hm⟩ := D.isCompact_boundary.exists_isMinOn (D.boundary_nonempty hd)
    (show ContinuousOn (fun y => ‖x-y‖) D.boundary from
      (continuous_const.sub continuous_id).norm.continuousOn)
  exact ⟨p,hx,hp,fun _ hy => hm hy⟩

lemma Near.pos {D : SmoothDomain d} {x p : V} (h : Near D x p) : 0 < ‖x-p‖ :=
  norm_pos_iff.mpr (sub_ne_zero.mpr fun he => (show D.ρ x < 0 from h.1).ne
    (he.symm ▸ h.2.1))

def derivativeFactor (d : ℕ) (L : ℝ) :=
  ((1+d : ℝ)*‖coords d‖) * ‖coords d‖ * L * (2:ℝ)^(3/4:ℝ)

theorem derivative_weighted (D : SmoothDomain d) (hd : 0 < d)
    {x p y : V} (hn : Near D x p) (hy : y ∈ D.boundary) (i : Fin d)
    {f : V → Ops d} {L : ℝ} (hL : 0 ≤ L)
    (hl : ‖f y-f p‖ ≤ L*‖y-p‖^(3/4:ℝ)) :
    ‖x-p‖^(1/2:ℝ) * ‖fderiv ℝ (kernelPair (coords d)) (x,y) (axes d i,0) *
        (normalMatrix D y * (f y - f p))‖ ≤
      derivativeFactor d L * ‖y-x‖^(-((d:ℝ)-1-3/4+1/2)) := by
  have hp := hn.pos
  have hm := hn.2.2 y hy
  have hxy : x ≠ y := sub_ne_zero.mp (norm_pos_iff.mp (hp.trans_le hm))
  have ht : ‖y-p‖ ≤ 2*‖y-x‖ := by
    have h := norm_sub_le_norm_sub_add_norm_sub y x p
    rw [norm_sub_rev x y] at hm
    linarith
  have h1 := derivative_size hd hxy i
  have h2 : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have h := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at h
  have h3 := hl.trans (mul_le_mul_of_nonneg_left
    (Real.rpow_le_rpow (norm_nonneg _) ht (by norm_num : (0:ℝ) ≤ 3/4)) hL)
  rw [Real.mul_rpow (by norm_num) (norm_nonneg _)] at h3
  have h4 := (norm_mul_le _ _).trans (mul_le_mul h2 h3 (norm_nonneg _) (norm_nonneg (coords d)))
  refine (mul_le_mul_of_nonneg_left ((norm_mul_le _ _).trans
    (mul_le_mul h1 h4 (norm_nonneg _) (by positivity))) (by positivity :
      0 ≤ ‖x-p‖^(1/2:ℝ))).trans ?_
  rw [norm_sub_rev x y] at hm
  have h5 := Real.rpow_le_rpow hp.le hm (by norm_num : (0:ℝ) ≤ 1/2)
  have h6 := hp.trans_le hm
  refine (mul_le_mul_of_nonneg_right h5 (by positivity)).trans ?_
  rw [← Real.rpow_natCast,one_div (‖y-x‖^(d:ℝ)),← Real.rpow_neg h6.le]
  have e : ‖y-x‖^(1/2:ℝ)*‖y-x‖^(-(d:ℝ))*‖y-x‖^(3/4:ℝ) =
      ‖y-x‖^(-((d:ℝ)-1-3/4+1/2)) := by
    rw [← Real.rpow_add h6,← Real.rpow_add h6];congr 1;ring
  rw [← e]
  unfold derivativeFactor
  exact le_of_eq (by ring)

theorem kernel_gradient (D : SmoothDomain d) (hd : 2 ≤ d) {a : V} (ha : a ∈ D.inner) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ x p, Near D x p → ∀ i : Fin d,
      ‖x-p‖^(1/2:ℝ) * ‖pd (axes d i) (szegoKernel D ha) x‖ ≤ C := by
  have hp : 0 < d := by omega
  have hσ := sphereArea_pos hp
  have hdr : (2:ℝ) ≤ d := by exact_mod_cast hd
  obtain ⟨A,hA,hbnd⟩ := D.exists_integral_rpow_neg_le hp
    (α := (d:ℝ)-1-3/4+1/2) (by linarith) (by linarith)
  obtain ⟨L,hL,hl⟩ := trace_holder D hd (by norm_num : (0:ℝ)<3/4) (by norm_num) ha
  let M := derivativeFactor d L
  have hM : 0 ≤ M := by unfold M derivativeFactor; positivity
  refine ⟨M*A / sphereArea d,by positivity,?_⟩
  intro x p hn i
  let f := continuousTrace D ha
  have he := remainder_pd D hp (h := szegoTrace D ha) (trace_ae D hd ha)
    (trace_continuous D hd ha) p hn.1 (axes d i)
  let t := ‖x-p‖^(1/2:ℝ)
  have ht : 0 ≤ t := by unfold t;positivity
  have hi := congrArg (t • ·) he
  rw [← integral_smul] at hi
  have h : ‖t • (sphereArea d • pd (axes d i) (szegoKernel D ha) x)‖ ≤ M*A := by
    change ‖t • (sphereArea d • pd (axes d i)
      (hardyField D (coords d) (szegoTrace D ha)) x)‖ ≤ _
    rw [hi]
    refine (norm_integral_le_of_norm_le ((hbnd x).1.const_mul M) ?_).trans ?_
    · filter_upwards [D.ae_mem_boundary] with y hy
      rw [norm_smul,Real.norm_of_nonneg ht]
      exact derivative_weighted D hp hn hy i hL (hl y hy p hn.2.1)
    · rw [integral_const_mul]
      exact mul_le_mul_of_nonneg_left (hbnd x).2 hM
  rw [norm_smul,norm_smul,Real.norm_of_nonneg ht,Real.norm_of_nonneg hσ.le] at h
  apply (le_div_iff₀ hσ).mpr
  rwa [mul_assoc,mul_comm _ (sphereArea d)]

end KS
end Szego.Geometry
