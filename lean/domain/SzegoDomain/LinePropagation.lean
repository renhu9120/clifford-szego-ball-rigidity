import SzegoDomain.WallSegments

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {U : Set (Space d)} {f : Space d → ℝ} {c : Space d} {R : ℝ}

def DerivativeChain (g : ℕ → ℝ → ℝ) : Prop :=
  ∀ k t, t ∈ Icc (0:ℝ) 1 → HasDerivWithinAt (g k) (g (k+1) t) (Icc 0 1) t

lemma chain_sample (k : ℕ) {a b : ℝ} (ha : 0 ≤ a) (hab : a < b) (hb : b ≤ 1/16) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ → ℝ) (E : ℝ), DerivativeChain g → 0 ≤ E →
      (∀ t ∈ Icc (0:ℝ) (1/16), |g 0 t| ≤ E) → ∃ t ∈ Icc a b, |g k t| ≤ C*E := by
  induction k generalizing a b with
  | zero =>
    refine ⟨1,one_pos,fun g E _ _ h => ⟨a,left_mem_Icc.mpr hab.le,?_⟩⟩
    rw [one_mul]
    exact h a ⟨ha,hab.le.trans hb⟩
  | succ k ih =>
    let x := (2*a+b)/3
    let y := (a+2*b)/3
    have hx : a < x := by unfold x;linarith
    have hy : y < b := by unfold y;linarith
    have hxy : x < y := by unfold x y;linarith
    obtain ⟨C,hC,h1⟩ := ih ha hx (by linarith)
    obtain ⟨B,hB,h2⟩ := ih (by linarith : 0 ≤ y) hy hb
    have hp := sub_pos.mpr hxy
    refine ⟨(B+C)/(y-x),by positivity,?_⟩
    intro g E hg hE h
    obtain ⟨s,⟨hs,hs'⟩,hsb⟩ := h1 g E hg hE h
    obtain ⟨t,⟨ht,ht'⟩,htb⟩ := h2 g E hg hE h
    have hst : s < t := by linarith
    have sub : Icc s t ⊆ Icc (0:ℝ) 1 := Icc_subset_Icc (by linarith) (by linarith)
    obtain ⟨z,⟨hz,hz'⟩,he⟩ := exists_hasDerivAt_eq_slope (g k) (g (k+1)) hst
      (fun u hu => (hg k u (sub hu)).continuousWithinAt.mono sub)
      (fun u hu => (hg k u (sub (Ioo_subset_Icc_self hu))).hasDerivAt
        (Icc_mem_nhds (by linarith [hu.1]) (by linarith [hu.2])))
    refine ⟨z,⟨by linarith,by linarith⟩,?_⟩
    rw [he,abs_div,abs_of_pos (sub_pos.mpr hst),div_mul_eq_mul_div]
    have ht1 : |g k t - g k s| ≤ (B+C)*E := (abs_sub _ _).trans (by linarith)
    have ht2 : y-x ≤ t-s := by linarith
    gcongr

theorem chain_propagate (m : ℕ) :
    ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ → ℝ) (E M : ℝ), DerivativeChain g → 0 ≤ E → 0 ≤ M →
      (∀ t ∈ Icc (0:ℝ) (1/16), |g 0 t| ≤ E) →
      (∀ t ∈ Icc (0:ℝ) 1, |g (m+1) t| ≤ M) → |g 0 1| ≤ C*(E+M) := by
  have aux (j : ℕ) (hj : j ≤ m+1) :
      ∃ C : ℝ, 0 < C ∧ ∀ (g : ℕ → ℝ → ℝ) (E M : ℝ), DerivativeChain g → 0 ≤ E → 0 ≤ M →
        (∀ t ∈ Icc (0:ℝ) (1/16), |g 0 t| ≤ E) →
        (∀ t ∈ Icc (0:ℝ) 1, |g (m+1) t| ≤ M) →
        ∀ t ∈ Icc (0:ℝ) 1, |g (m+1-j) t| ≤ C*(E+M) := by
    induction j with
    | zero =>
      refine ⟨1,one_pos,fun g E M _ hE _ _ h t ht => ?_⟩
      simpa using (h t ht).trans (le_add_of_nonneg_left hE)
    | succ j ih =>
      let k := m+1-(j+1)
      obtain ⟨B,hB,hb⟩ := ih (by omega)
      obtain ⟨A,hA,ha⟩ := chain_sample k (le_refl 0) (by norm_num : (0:ℝ)<1/16) le_rfl
      refine ⟨A+B,by positivity,?_⟩
      intro g E M hg hE hM h hm t ht
      obtain ⟨s,⟨hs,hs'⟩,he⟩ := ha g E hg hE h
      have hb' := hb g E M hg hE hM h hm
      rw [show m+1-j = k+1 by unfold k;omega] at hb'
      have hi := (convex_Icc (0:ℝ) 1).norm_image_sub_le_of_norm_hasDerivWithin_le
        (hg k) (C := B*(E+M)) (fun u hu => by rw [Real.norm_eq_abs];exact hb' u hu)
        (show s ∈ Icc (0:ℝ) 1 from ⟨hs,by linarith⟩) ht
      rw [Real.norm_eq_abs,Real.norm_eq_abs] at hi
      have hd : |t-s| ≤ 1 := abs_le.mpr ⟨by linarith [ht.1],by linarith [ht.2]⟩
      have hl := hi.trans (mul_le_of_le_one_right (by positivity) hd)
      change |g k t| ≤ _
      have htt : |g k t| ≤ |g k t - g k s| + |g k s| := by
        simpa using abs_add_le (g k t - g k s) (g k s)
      nlinarith
  obtain ⟨C,hC,h⟩ := aux (m+1) le_rfl
  rw [Nat.sub_self] at h
  exact ⟨C,hC,fun g E M hg he hm h1 h2 => h g E M hg he hm h1 h2 1 (right_mem_Icc.mpr zero_le_one)⟩

end KS
end Szego.Geometry
