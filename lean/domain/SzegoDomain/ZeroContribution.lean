import SzegoDomain.LogExchange

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

lemma dual_bound (h : BoundaryData D f k) {m : ℕ} (hz : AtLeast D f p m) :
    ∃ C : ℝ, ∀ j, ((m:ℝ)*height j-C) *
      (∫ x in D.inner, Δ D (logPlus (tiny j) (radial p)) x) -
        m*(∫ y, tailWeight y) ≤ dual D f (radial p) j := by
  obtain ⟨C,hC⟩ := hz.log_bound h.nn
  refine ⟨C,fun j => ?_⟩
  let w := Δ D (logPlus (tiny j) (radial p))
  let z (x : V) := Real.log (1 + radial p x / tiny j)
  have ht := tiny_pos j
  have hc : Continuous z :=
    (continuous_const.add ((radial_reg p).continuous.div_const _)).log
      (fun y => by change 1 + radial p y / tiny j ≠ 0; unfold radial; positivity)
  have hw : ContinuousOn w (closure D.inner) := lap_cont ((point_data hz.1).reg ht)
  have hi : IntegrableOn (fun x => z x * w x) D.inner volume :=
    inner_integrable_cont D (hc.continuousOn.mul hw)
  have hu := inner_integrable_cont D hw
  have hv := inner_integrable_cont D ((h.reg (tiny_pos (twice j))).continuousOn.neg.mul hw)
  have hl : (∫ x in D.inner, z x * w x) ≤ ∫ y, tailWeight y := loss_uniform D p ht
  refine (sub_le_sub_left (mul_le_mul_of_nonneg_left hl (Nat.cast_nonneg m)) _).trans ?_
  unfold dual
  change ((m:ℝ)*height j-C) * (∫ x in D.inner, w x) - _ ≤ _
  rw [← integral_const_mul,← integral_const_mul,← integral_sub
    (hu.const_mul ((m:ℝ)*height j-C)) (hi.const_mul (m:ℝ))]
  refine integral_mono_ae ?_ hv ?_
  · exact (hu.const_mul _).sub (hi.const_mul _)
  filter_upwards [ae_restrict_mem D.isOpen_inner.measurableSet] with y hy
  have hk : 0 ≤ w y := by unfold w;rw [radial_charge hy _ ht];positivity
  change ((m:ℝ)*height j-C)*w y - m*(z y*w y) ≤ -logPlus (tiny (twice j)) f y * w y
  rw [← mul_assoc (m:ℝ) (z y),← sub_mul]
  exact mul_le_mul_of_nonneg_right (by unfold z;linarith [hC j y (subset_closure hy)]) hk

theorem contribution (h : BoundaryData D f k) {m : ℕ} (hz : AtLeast D f p m) :
    ∃ b : ℕ → ℝ, Tendsto b atTop (𝓝 (m*mass D p)) ∧ ∀ j, b j ≤ weighted D f (radial p) j := by
  obtain ⟨C,hC⟩ := dual_bound h hz
  let q (j) := ∫ x in D.inner, Δ D (logPlus (tiny j) (radial p)) x
  have hq : Tendsto q atTop (𝓝 (mass D p)) := by
    rw [← (index_total hz.1).2.1]
    exact (point_data hz.1).total tiny_pos tiny_zero
  let K := (m:ℝ)*(∫ y, tailWeight y)
  have hu := (((tendsto_const_nhds (x := (m:ℝ))).sub
    ((tendsto_const_nhds (x := C)).div_atTop height_inf)).mul hq).sub
      ((tendsto_const_nhds (x := K)).div_atTop height_inf)
  have hv := hu.add (swap_limit h (point_data hz.1))
  rw [sub_zero,sub_zero,add_zero] at hv
  refine ⟨_,hv,fun j => ?_⟩
  have he : (((m:ℝ) * height j - C) * q j - K) / height j ≤
      dual D f (radial p) j / height j := div_le_div_of_nonneg_right (hC j) (height_pos j).le
  have hm : ((m:ℝ) - C/height j)*q j-K/height j =
      (((m:ℝ)*height j-C)*q j - K)/height j := by
    have := height_pos j
    field_simp
    <;> ring
  change (m-C/height j)*q j-K/height j +
    (weighted D f (radial p) j-dual D f (radial p) j/height j) ≤ _
  linarith


end Szego.Geometry.Counting
