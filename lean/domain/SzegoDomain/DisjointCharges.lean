import SzegoDomain.ZeroContribution

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def sepCost (s : Finset V) (p : V) := ∑ q ∈ s, |Real.log ((‖q-p‖/2)^2)|

lemma pole_upper (p x : V) (j : ℕ) : -normalized j (radial p) x ≤ 1 := by
  have h := Real.log_le_log (tiny_pos j)
    (le_add_of_nonneg_right (sq_nonneg ‖x-p‖))
  rw [log_tiny] at h
  rw [normalized,logPlus,radial,← neg_div,div_le_iff₀ (height_pos j),one_mul]
  linarith

lemma off_pole_upper {s : Finset V} {q : V} (hq : q ∈ s) (hne : p ≠ q)
    (hx : ‖x-q‖ ≤ ‖x-p‖) (j : ℕ) :
    -normalized j (radial p) x ≤ sepCost s p / height j := by
  have hh : 0 < ‖q-p‖ := norm_pos_iff.mpr (sub_ne_zero.mpr hne.symm)
  have hu := norm_sub_le_norm_sub_add_norm_sub q x p
  rw [norm_sub_rev q x] at hu
  have ht : (‖q-p‖/2)^2 ≤ ‖x-p‖^2 :=
    pow_le_pow_left₀ (by positivity) (by linarith) 2
  have he := Real.log_le_log (by positivity : 0 < (‖q-p‖/2)^2)
    (ht.trans (le_add_of_nonneg_left (tiny_pos j).le))
  rw [normalized,logPlus,radial,← neg_div]
  refine div_le_div_of_nonneg_right ?_ (height_pos j).le
  exact ((neg_le_neg he).trans (neg_le_abs _)).trans (Finset.single_le_sum
    (f := fun z => |Real.log ((‖z-p‖/2)^2)|) (fun _ _ => abs_nonneg _) hq)

lemma finite_upper (s : Finset V) (x : V) (j : ℕ) :
    ∑ p ∈ s, -normalized j (radial p) x ≤ 1 + (∑ p ∈ s, sepCost s p) / height j := by
  classical
  by_cases hs : s.Nonempty
  · obtain ⟨q,hq,hm⟩ := s.exists_min_image (fun p => ‖x-p‖) hs
    rw [← Finset.add_sum_erase s _ hq]
    refine add_le_add (pole_upper _ _ _) ?_
    rw [Finset.sum_div]
    refine le_trans ?_ (Finset.sum_le_sum_of_subset_of_nonneg (Finset.erase_subset q s) ?_)
    · apply Finset.sum_le_sum
      intro p hp
      exact off_pole_upper hq (Finset.mem_erase.mp hp).1 (hm _ (Finset.mem_erase.mp hp).2) j
    · intro p _ _
      exact div_nonneg (Finset.sum_nonneg (fun _ _ => abs_nonneg _)) (height_pos j).le
  · simp [Finset.not_nonempty_iff_eq_empty.mp hs]

lemma charge_sum_bound (h : Profile D f k) (s : Finset V)
    (hs : ∀ p ∈ s, p ∈ closure D.inner) (j : ℕ) :
    (∑ p ∈ s, weighted D f (radial p) j) ≤
      (1+(∑ p ∈ s, sepCost s p) / height j) *
        ∫ x in D.inner, Δ D (logPlus (tiny (twice j)) f) x := by
  let G := Δ D (logPlus (tiny (twice j)) f)
  have hi := inner_integrable_cont D (lap_cont (h.reg (tiny_pos (twice j))))
  have hu (p) (hp : p ∈ s) := weighted_int h.data (point_data (hs p hp)) j
  unfold weighted
  rw [← integral_finsetSum _ hu,← integral_const_mul]
  refine integral_mono_ae (integrable_finsetSum _ hu) (hi.const_mul _) ?_
  filter_upwards [h.charge_nn (tiny_pos (twice j))] with x hx
  rw [← Finset.sum_mul]
  exact mul_le_mul_of_nonneg_right (finite_upper s x j) hx

theorem count_bound (h : Profile D f k) (s : Finset V) (m : V → ℕ)
    (hs : ∀ p ∈ s, AtLeast D f p (m p)) :
    (∑ p ∈ s, (m p:ℝ)*mass D p) ≤ ∫ y, k y ∂D.surfaceMeasure := by
  choose! b hb hu using fun p hp => contribution h.data (hs p hp)
  have he := tendsto_finsetSum s hb
  have ht := (h.data.total tiny_pos tiny_zero).comp twice_top
  have hc := (tendsto_const_nhds (x := ∑ p ∈ s, sepCost s p)).div_atTop height_inf
  have hh := (hc.const_add 1).mul ht
  rw [add_zero,one_mul] at hh
  apply le_of_tendsto_of_tendsto he hh
  exact Eventually.of_forall fun j =>
    (Finset.sum_le_sum fun p hp => hu p hp j).trans
      (charge_sum_bound h s (fun p hp => (hs p hp).1) j)


end Szego.Geometry.Counting
