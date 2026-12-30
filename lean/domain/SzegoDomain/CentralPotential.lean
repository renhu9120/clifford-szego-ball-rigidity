import SzegoDomain.Potentials

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

lemma central_system {A : Type*} [NormedRing A] [NormedAlgebra ℝ A]
    (hd : 2 < d) (e u : Fin d → A) (hs : ∀ i, e i * e i = 1)
    (ha : ∀ i j, i ≠ j → e i * e j = -(e j * e i))
    (hc : ∀ i j k, Commute (u i) (e j * e k))
    (h : ∑ i, e i * u i = 0) : ∀ i, u i = 0 := by
  let R := ∑ i, u i * e i
  have he (j) : R * e j = (2:ℝ) • u j := by
    have hz : ∑ i, u i * (e j * e i) = 0 := by
      have eq := congrArg (e j * ·) h
      rw [Finset.mul_sum,mul_zero] at eq
      exact (Finset.sum_congr rfl (fun i _ =>
        (hc i j i).eq.trans (mul_assoc _ _ _))).trans eq
    unfold R
    rw [Finset.sum_mul,← add_zero (∑ i, u i * e i * e j),← hz,← Finset.sum_add_distrib]
    rw [Finset.sum_eq_single j]
    · rw [mul_assoc,hs,mul_one,two_smul]
    · intro i _ hn
      rw [mul_assoc,ha i j hn,mul_neg,neg_add_cancel]
    · simp
  have hr : (d : ℝ) • R = (2:ℝ) • R := by
    calc
      _ = ∑ j : Fin d, R * e j * e j := by
        simp only [mul_assoc,hs,mul_one,Finset.sum_const,Finset.card_univ,Fintype.card_fin,
          Nat.cast_smul_eq_nsmul]
      _ = _ := by simp_rw [he,smul_mul_assoc,← Finset.smul_sum];rfl
  have hn : (2:ℝ) < d := by exact_mod_cast hd
  have hr0 := (smul_eq_zero.mp (show ((d:ℝ)-2) • R = 0 by rw [sub_smul,hr,sub_self])).resolve_left
    (sub_ne_zero.mpr hn.ne')
  intro j
  have ht := he j
  rw [hr0,zero_mul] at ht
  exact (smul_eq_zero.mp ht.symm).resolve_left (by norm_num)

lemma central_flat {G : V → Ops d} {z : V} (hd : 2 < d)
    (hg : DifferentiableAt ℝ G z)
    (hm : leftD (axes d) (coords d ∘ axes d) G z = 0)
    (hc : ∀ i j : Fin d, ∀ᶠ x in 𝓝 z, Commute (G x) (gamma i * gamma j)) :
    fderiv ℝ G z = 0 := by
  let u := fun i => pd (axes d i) G z
  have hu (k i j) : Commute (u k) (gamma i * gamma j) := by
    let L := ContinuousLinearMap.mul ℝ (Ops d) (gamma i * gamma j)
    let R := (ContinuousLinearMap.mul ℝ (Ops d)).flip (gamma i * gamma j)
    have e : R ∘ G =ᶠ[𝓝 z] L ∘ G := (hc i j).mono fun _ h => h.eq
    have eq := DFunLike.congr_fun (e.fderiv_eq (𝕜 := ℝ)) (axes d k)
    change pd (axes d k) (R ∘ G) z = pd (axes d k) (L ∘ G) z at eq
    rw [pd_map R hg,pd_map L hg] at eq
    exact eq
  have ha (i j : Fin d) (h : i ≠ j) : gamma i * gamma j = -(gamma j * gamma i) := by
    simpa only [coords_axis] using (axes_frame d).anti i j h
  simp only [leftD,Function.comp_apply,coords_axis] at hm
  have hz := central_system hd gamma u gamma_sq ha hu hm
  apply ContinuousLinearMap.ext
  intro w
  rw [← (axes d).sum_repr w,map_sum]
  simp only [map_smul,show ∀ i, fderiv ℝ G z (axes d i) = 0 from hz,smul_zero,
    Finset.sum_const_zero,zero_apply]

theorem WeightMoments.constant_inside {D : SmoothDomain d} {B : V → Ops d}
    (h : WeightMoments D B) (hd : 2 < d) (hc : IsPreconnected D.inner) :
    ∃ c : Ops d, ∀ z ∈ D.inner, layer D (coords d) B z = c := by
  obtain ⟨a,ha⟩ := D.exists_neg
  have hp : 0 < d := by omega
  have he (z) (hz : z ∈ D.inner) := layer_inner D hp (axes_frame d) h.base.1 hz
  have hz (z) (h0 : z ∈ D.inner) : fderiv ℝ (layer D (coords d) B) z = 0 := by
    apply central_flat hd ((he z h0).1.differentiableAt (by simp)) (he z h0).2
    intro i j
    filter_upwards [D.isOpen_inner.mem_nhds h0] with y hy
    exact h.central hp (show y ∉ D.boundary from (show D.ρ y < 0 from hy).ne) i j
  exact ⟨_,fun z hy => D.isOpen_inner.is_const_of_fderiv_eq_zero hc
    (fun x hx => ((he x hx).1.differentiableAt (by simp)).differentiableWithinAt) hz hy
      (show a ∈ D.inner from ha)⟩

end Para
end Szego.Geometry
