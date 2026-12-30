import SzegoDomain.PlaneLog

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


def Holomorphic (Ω : SmoothDomain 2) (f : V → Cl 1) : Prop :=
  ∀ y ∈ Ω.inner, ContDiffAt ℝ 1 f y ∧ equation .left f y

def ZeroBoundary (Ω : SmoothDomain 2) (f : V → Cl 1) : Prop :=
  ∀ᵐ y ∂Ω.surfaceMeasure, ∀ r : ℝ, 1 < r → Tendsto f (coneFilter Ω y r) (𝓝 0)

lemma holomorphic_iff :
    Affine.LeftSystem Ω f ↔ Holomorphic Ω f := by
  constructor
  · intro h y hy
    refine ⟨(h y hy).1.1.of_le (by norm_num),left_iff_right.mpr ?_⟩
    change rightD (axes 2) (gen 1) f y = 0
    rw [rightD,Fin.sum_univ_succ,Fin.sum_univ_one,gen_zero,gen_succ,mul_one,
      (h y hy).2,mul_assoc,gen_sq,mul_neg_one,add_neg_cancel]
  · intro h y hy
    have hh := Affine.local_smooth (by decide : 0 < 1)
      (D := Ω) (F := f) (fun _ h' => (h _ h').1) (fun _ h' => (h _ h').2) hy
    refine ⟨equation_harmonic .left (hh.of_le (by simp))
      (eventually_of_mem (Ω.isOpen_inner.mem_nhds hy) fun _ h' => (h _ h').2),?_⟩
    intro j
    have he := left_iff_right.mp (h y hy).2
    change rightD (axes 2) (gen 1) f y = 0 at he
    rw [rightD,Fin.sum_univ_succ,Fin.sum_univ_one,gen_zero,gen_succ,mul_one] at he
    have hu := congrArg (· * generator (0:Fin 1)) he
    rw [add_mul,mul_assoc,gen_sq,mul_neg_one,zero_mul,← sub_eq_add_neg,sub_eq_zero] at hu
    rw [Subsingleton.elim j 0]
    exact hu.symm

lemma right_holomorphic_iff : Affine.RightSystem Ω f ↔ Holomorphic Ω f := by
  have hh : Affine.rev 1 ∘ f = f := funext fun _ => reverse_plane _
  rw [Affine.systems_turn,hh,holomorphic_iff]

theorem products_iff :
    (Affine.LeftProducts Ω f ↔ Holomorphic Ω f) ∧
    (Affine.RightProducts Ω f ↔ Holomorphic Ω f) :=
  ⟨(Affine.left_criterion (by decide : 0 < 1)).trans holomorphic_iff,
    (Affine.right_criterion (by decide : 0 < 1)).trans right_holomorphic_iff⟩

lemma Holomorphic.mul (hf : Holomorphic Ω f) (hg : Holomorphic Ω g) :
    Holomorphic Ω (fun y => f y * g y) := fun y hy =>
  ⟨(hf y hy).1.mul (hg y hy).1, mono_product
    ((hf y hy).1.differentiableAt one_ne_zero) ((hg y hy).1.differentiableAt one_ne_zero)
      (hf y hy).2 (hg y hy).2⟩

lemma Holomorphic.sub (hf : Holomorphic Ω f) (hg : Holomorphic Ω g) :
    Holomorphic Ω (fun y => f y - g y) := by
  intro y hy
  refine ⟨(hf y hy).1.sub (hg y hy).1,?_⟩
  have he := (((hf y hy).1.differentiableAt one_ne_zero).hasFDerivAt.fun_sub
    ((hg y hy).1.differentiableAt one_ne_zero).hasFDerivAt).fderiv
  have h : leftD (axes 2) (gen 1) (fun y => f y - g y) y =
      leftD (axes 2) (gen 1) f y - leftD (axes 2) (gen 1) g y := by
    simp only [leftD,pd,he,sub_apply,mul_sub,Finset.sum_sub_distrib]
  exact h.trans (sub_eq_zero.mpr ((show leftD (axes 2) (gen 1) f y = 0 from (hf y hy).2).trans
    (show leftD (axes 2) (gen 1) g y = 0 from (hg y hy).2).symm))

lemma holomorphic_constant (c : Cl 1) : Holomorphic Ω (fun _ => c) :=
  fun _ _ => ⟨contDiffAt_const,by simp [equation,leftD,pd]⟩

def coordinate (a y : V) := regPara 1 (y-a)

lemma coordinate_reg (a : V) : ContDiff ℝ ∞ (coordinate a) :=
  (regPara 1).contDiff.comp (contDiff_id.sub contDiff_const)

lemma coordinate_unit (hx : x ≠ a) : IsUnit (coordinate a x) := by
  apply unit_of_ne
  intro h
  have hh := norm_para (x-a)
  rw [show regPara 1 (x-a) = 0 from h,mul_zero] at hh
  exact smul_ne_zero (pow_ne_zero 2 (norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx))) one_ne_zero hh.symm

lemma coordinate_mono (a : V) : Holomorphic Ω (coordinate a) := by
  intro y hy
  refine ⟨(coordinate_reg a).contDiffAt.of_le (by simp),?_⟩
  have hd : HasFDerivAt (fun z => z-a) (ContinuousLinearMap.id ℝ V) y :=
    (hasFDerivAt_id (𝕜 := ℝ) y).sub_const a
  have hh : fderiv ℝ (coordinate a) y = regPara 1 := by
    have hu := ((regPara 1).hasFDerivAt.comp y hd).fderiv
    rw [ContinuousLinearMap.comp_id] at hu
    exact hu
  change leftD (axes 2) (gen 1) (coordinate a) y = 0
  rw [leftD,Fin.sum_univ_succ,Fin.sum_univ_one]
  simp only [pd,hh,Affine.test_axis,gen_zero,gen_succ,
    gen_sq,one_mul,add_neg_cancel]


end Szego.Geometry.Para.Plane.Products
