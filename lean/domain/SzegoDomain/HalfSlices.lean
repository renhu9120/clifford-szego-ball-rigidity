import SzegoDomain.HalfCoordinates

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

variable {E : Type} [NormedAddCommGroup E] [NormedSpace ℝ E] [CompleteSpace E]

def cutDerivative (i : Fin (n+1)) (g : W → E) :=
  (upper n).indicator (fun x => pd (axes (n+1) i) g x)

lemma upper_sub : upper n ⊆ closedUpper n := fun x hx => (show 0 < x 0 from hx).le

lemma line_identity (i : Fin (n+1)) (z : Z) {g : W → E}
    (hg : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 g x)
    {R : ℝ} (hc : ∀ x ∈ closedUpper n, R < ‖x‖ → g x = 0)
    (hi : Integrable (fun t => cutDerivative i g (lineAt i z t))) :
    (∫ t, cutDerivative i g (lineAt i z t)) =
      if i = 0 then -g (spatial n z) else 0 := by
  let G := g ∘ lineAt i z
  let B (t) := pd (axes (n+1) i) g (lineAt i z t)
  have hd (t) (ht : lineAt i z t ∈ closedUpper n) : HasDerivAt G (B t) t :=
    ((hg _ ht).differentiableAt one_ne_zero).hasFDerivAt.comp_hasDerivAt t (line_deriv i z t)
  have ht (h : ∀ᶠ t in atTop, lineAt i z t ∈ closedUpper n) : Tendsto G atTop (𝓝 0) := by
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [h,eventually_gt_atTop R] with t hu he
    exact (hc _ hu (he.trans_le ((le_abs_self _).trans (line_lower i z t)))).symm
  split
  next h =>
    have hm (t) : lineAt i z t 0 = t := h ▸ line_coord _ _ _
    have hs (t) (hp : 0 ≤ t) : lineAt i z t ∈ closedUpper n := by
      change 0 ≤ lineAt i z t 0
      rwa [hm]
    have he : (fun t => cutDerivative i g (lineAt i z t)) = (Ioi 0).indicator B := by
      funext t
      simp only [cutDerivative,indicator,upper,mem_ofPred_eq,hm,mem_Ioi,B]
    rw [he] at hi ⊢
    rw [integral_indicator measurableSet_Ioi,integral_Ioi_of_hasDerivAt_of_tendsto
      (hd 0 (hs _ le_rfl)).continuousAt.continuousWithinAt
      (fun t h' => hd t (hs _ (le_of_lt h')))
      ((integrable_indicator_iff measurableSet_Ioi).mp hi)
      (ht ((eventually_ge_atTop 0).mono hs)),zero_sub]
    simp [G,h,line_base]
  next h =>
    by_cases hp : 0 < lineAt i z 0 0
    · have hs (t) : lineAt i z t ∈ upper n := by
        change 0 < lineAt i z t 0; rwa [line_side h]
      have he : (fun t => cutDerivative i g (lineAt i z t)) = B :=
        funext fun t => indicator_of_mem (hs t) _
      rw [he] at hi ⊢
      have hb : Tendsto G atBot (𝓝 0) := by
        refine tendsto_const_nhds.congr' ?_
        filter_upwards [eventually_lt_atBot (-R)] with t hu
        exact (hc _ (upper_sub (hs t)) ((show R < -t by linarith).trans_le
          ((neg_le_abs _).trans (line_lower i z t)))).symm
      rw [integral_of_hasDerivAt_of_tendsto (fun t => hd t (upper_sub (hs t))) hi hb
        (ht (Eventually.of_forall fun t => upper_sub (hs t))),sub_self]
    · have hz (t) : lineAt i z t ∉ upper n := by
        change ¬0 < lineAt i z t 0; rwa [line_side h]
      simp only [cutDerivative,indicator_of_notMem (hz _),integral_zero]

lemma half_pd (i : Fin (n+1)) {g : W → E}
    (hg : ∀ x ∈ closedUpper n, ContDiffAt ℝ 1 g x)
    {R : ℝ} (hc : ∀ x ∈ closedUpper n, R < ‖x‖ → g x = 0)
    (hi : IntegrableOn (fun x => pd (axes (n+1) i) g x) (upper n)) :
    (∫ x in upper n, pd (axes (n+1) i) g x) =
      if i = 0 then -(∫ z : Fin n → ℝ, g (spatial n z)) else 0 := by
  have hm := (upper_open (n := n)).measurableSet
  have hh : Integrable (cutDerivative i g ∘ splitLine i) (volume.prod volume) :=
    ((split_volume i).integrable_comp_emb (split_embed i)).mpr ((integrable_indicator_iff hm).mpr hi)
  rw [← integral_indicator hm,← (split_volume i).integral_comp (split_embed i)]
  refine (integral_prod_symm _ hh).trans ?_
  refine Eq.trans (integral_congr_ae (hh.prod_left_ae.mono fun z hz =>
    line_identity i z hg hc hz)) ?_
  by_cases h : i = 0 <;> simp [h,integral_neg]


end Half
end Covariance
end Para
end Szego.Geometry
