import SzegoDomain.AffineSplit

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Plane
open KS NT Covariance Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : SmoothDomain 2} {x : Space 2}
variable {f g : Space 2 → Cl 1} {side : Side}


lemma reverse_plane (z : Cl 1) : Affine.rev 1 z = z := by
  have hone : Affine.rev 1 1 = 1 := by rw [← gen_zero 1];exact Affine.rev_para _
  have hw (s : Finset (Fin 1)) : Affine.rev 1 (word s) = word s := by
    have he (l : List (Fin 1)) (hl : l.Nodup) :
        Affine.rev 1 (l.map generator).prod = (l.map generator).prod := by
      have hs := hl.length_le_card
      rw [Fintype.card_fin] at hs
      match l with
      | [] => exact hone
      | [a] => simp only [List.map_cons,List.map_nil,List.prod_cons,List.prod_nil,mul_one,
          Affine.rev_generator]
      | _::_::_ => simp at hs
    unfold word
    apply he
    exact Finset.sort_nodup _ _
  rw [← (bladeBasis 1).sum_repr z,map_sum]
  simp only [map_smul,bladeBasis_apply,hw]

lemma comm (u v : Cl 1) : u*v = v*u := by
  have h := Affine.rev_mul u v
  simpa only [reverse_plane] using h

lemma left_iff_right : equation .left f x ↔ equation .right f x := by
  have he : leftD (axes 2) (gen 1) f x = rightD (axes 2) (gen 1) f x :=
    Finset.sum_congr rfl fun _ _ => comm _ _
  exact Eq.to_iff (congrArg (· = 0) he)

lemma to_left (h : equation side f x) : equation .left f x := by
  cases side
  · exact h
  · exact left_iff_right.mpr h

lemma unit_of_ne {z : Cl 1} (hz : z ≠ 0) : IsUnit z := by
  let M := encode 1 z
  have he : M ∈ evenAlg 2 := represent_even _
  obtain ⟨c,hc⟩ := matrix_real ((evenAlg _).mul_mem (even_transpose he) he)
    (by rw [transpose_mul,transpose_twice])
  have hn : c ≠ 0 := by
    intro hh
    rw [hh,zero_smul] at hc
    have h0 : (axes_pairing 2).rev M * M = 0 := hc
    have hu := (axes_pairing 2).definite M (by rw [h0,map_zero])
    exact hz (represent_injective 1 (hu.trans (map_zero _).symm))
  have h₁ : (c⁻¹ • Model.trans 2 M) * M = 1 := by
    rw [smul_mul_assoc,hc,inv_smul_smul₀ hn]
  exact (encode_unit_iff z).mp (inverse_pair (reverse_inverse h₁)).1

def modulus (z : Cl 1) : ℝ := |(encode 1 z).det|

lemma modulus_nonneg (z : Cl 1) : 0 ≤ modulus z := abs_nonneg _

lemma modulus_continuous : Continuous modulus :=
  ((smooth_det 2).continuous.comp (encode 1).continuous).abs

lemma modulus_zero (z : Cl 1) : modulus z = 0 ↔ z = 0 := by
  rw [modulus,abs_eq_zero]
  constructor
  · intro h
    by_contra hz
    have he := (encode_unit_iff z).mpr (unit_of_ne hz)
    have ht : (Ring.inverse (encode 1 z)).det * (encode 1 z).det = 1 := by
      rw [← det_multiply,Ring.inverse_mul_cancel _ he]
      exact map_one (LinearMap.det (A := ℝ) (M := Spin 2))
    exact right_ne_zero_of_mul_eq_one ht h
  · rintro rfl
    rw [map_zero]
    change LinearMap.det (0 : Module.End ℝ (Spin 2)) = 0
    rw [LinearMap.det_zero,zero_pow (Module.finrank_pos (R := ℝ) (M := Spin 2)).ne']


end Szego.Geometry.Para.Plane
