import SzegoDomain.PlaneProductsPole

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Plane.Products
open KS NT Covariance Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : SmoothDomain 2} {x : Space 2}
variable {f g : Space 2 → Cl 1} {side : Side}

variable {a : Space 2} {ha : a ∈ Ω.inner}
variable {A B : Space 2 → Cl 1}


def firstError (ha : a ∈ Ω.inner) (A : V → Cl 1) (x : V) :=
  A x * kernel Ω ha x - 1

def secondError (ha : a ∈ Ω.inner) (B : V → Cl 1) (x : V) :=
  B x * poleTimes ha x - coordinate a x

lemma units_of_trace (ht : inverseTrace Ω (leftBoundary Ω ha) A) : boundaryUnits Ω ha := by
  filter_upwards [ht] with y hy
  obtain ⟨c,hc,_⟩ := hy
  exact (inverse_pair (reverse_inverse hc)).1

lemma first_zero (ht : inverseTrace Ω (leftBoundary Ω ha) A) : ZeroBoundary Ω (firstError ha A) := by
  filter_upwards [ht,kernel_limit ha] with y hy hk
  obtain ⟨c,hc,he⟩ := hy
  intro r hr
  have hh := ((he r hr).mul (hk r hr)).sub (tendsto_const_nhds (x := (1:Cl 1)))
  rw [hc,sub_self] at hh
  exact hh

lemma second_zero (ht : inverseTrace Ω (rightBoundary Ω ha) B) : ZeroBoundary Ω (secondError ha B) := by
  filter_upwards [ht,pole_limit ha] with y hy hk
  obtain ⟨c,hc,he⟩ := hy
  intro r hr
  have hu := ((coordinate_reg a).continuous.tendsto y).mono_left
    ((cone_inside Ω y r).trans nhdsWithin_le_nhds)
  have hh := ((he r hr).mul (hk r hr)).sub hu
  rw [← mul_assoc c,comm c (coordinate a y),mul_assoc,hc,mul_one,sub_self] at hh
  exact hh

lemma first_holo (ha : a ∈ Ω.inner) (h : Holomorphic Ω A) : Holomorphic Ω (firstError ha A) :=
  (h.mul (kernel_holomorphic ha)).sub (holomorphic_constant 1)

lemma second_holo (ha : a ∈ Ω.inner) (h : Holomorphic Ω B) : Holomorphic Ω (secondError ha B) :=
  (h.mul (pole_holomorphic ha)).sub (coordinate_mono a)

theorem first_case (h : First Ω ha) : ∃ A : V → Cl 1, Holomorphic Ω A ∧
    inverseTrace Ω (leftBoundary Ω ha) A ∧
    Holomorphic Ω (firstError ha A) ∧ ZeroBoundary Ω (firstError ha A) := by
  obtain ⟨A,ht,he⟩ := h
  have hp := (Affine.split_first (by decide : 0 < 1) (units_of_trace ht) he).2
  have hh := products_iff.1.mp hp
  exact ⟨A,hh,ht,first_holo ha hh,first_zero ht⟩

theorem admissible_case (h : Admissible Ω ha A B) :
    Holomorphic Ω A ∧ Holomorphic Ω B ∧
    Holomorphic Ω (firstError ha A) ∧ ZeroBoundary Ω (firstError ha A) ∧
    Holomorphic Ω (secondError ha B) ∧ ZeroBoundary Ω (secondError ha B) := by
  have hs : Affine.HarmonicSum Ω ha A B := h.2.2
  obtain ⟨_,_,hl,hr⟩ := Affine.split_sum (by decide : 0 < 1) (units_of_trace h.1) hs
  have hA := products_iff.1.mp hl
  have hB := products_iff.2.mp hr
  exact ⟨hA,hB,first_holo ha hA,first_zero h.1,second_holo ha hB,second_zero h.2.1⟩

theorem first_exact (h : EqOn (firstError ha A) (fun _ => 0) Ω.inner) (hx : x ∈ Ω.inner) :
    IsUnit (kernel Ω ha x) ∧ Ring.inverse (kernel Ω ha x) = A x :=
  inverse_pair (reverse_inverse (sub_eq_zero.mp (h hx)))

theorem second_exact (h : EqOn (secondError ha B) (fun _ => 0) Ω.inner) (hx : x ∈ Ω.inner)
    (hn : x ≠ a) : IsUnit (rightKernel Ω ha x) ∧ Ring.inverse (rightKernel Ω ha x) = B x := by
  have he : B x * poleTimes ha x = coordinate a x := sub_eq_zero.mp (h hx)
  rw [pole_times_off ha hn,← mul_assoc,comm (B x) (coordinate a x),mul_assoc] at he
  exact inverse_pair (reverse_inverse ((coordinate_unit hn).mul_right_inj.mp
    (he.trans (mul_one _).symm)))

theorem second_at (h : EqOn (secondError ha B) (fun _ => 0) Ω.inner) : B a = 0 := by
  have he : B a * poleTimes ha a = coordinate a a := sub_eq_zero.mp (h ha)
  rw [pole_times_at,residue,mul_smul_comm,mul_one,coordinate,sub_self,map_zero] at he
  exact (smul_eq_zero.mp he).resolve_left (inv_ne_zero (sphereArea_pos (by decide : 0 < 2)).ne')


end Szego.Geometry.Para.Plane.Products
