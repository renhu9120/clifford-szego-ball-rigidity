import SzegoDomain.MinimumPrinciple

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

def line (i : Fin n) := linearTest (axes (n+1)).toBasis (regPara n) i

lemma line_value (i : Fin n) (v : W) :
    line i v = v i.succ • (1 : Cl n) - v 0 • generator i := by
  have ht (j : Fin (n+1)) : (axes (n+1)).toBasis.coord j v = v j := by
    change ((axes (n+1)).repr v).ofLp j = _
    rw [OrthonormalBasis.repr_apply_apply,axes,EuclideanSpace.basisFun_apply]
    simp [EuclideanSpace.inner_single_left]
  change ((axes (n+1)).toBasis.coord i.succ v) • (1 : Cl n) -
    ((axes (n+1)).toBasis.coord 0 v) • regPara n (axes (n+1) i.succ) = _
  rw [ht,ht,regPara_eq,← gen,gen_succ]

lemma line_left (i : Fin n) (y : W) : equation .left (line i) y := by
  have hz : regPara n ((axes (n+1)).toBasis 0) = 1 := by
    change regPara n (axes (n+1) 0) = _
    rw [regPara_eq,← gen,gen_zero]
  have he : regPara n ∘ (axes (n+1)).toBasis = gen n := funext fun j => regPara_eq _
  have h := linearTest_left _ (regPara n) hz i y
  rw [he] at h
  exact h

lemma line_unit (i : Fin n) {v : W} (h : v i.succ ≠ 0 ∨ v 0 ≠ 0) :
    IsUnit (line i v) := by
  let r := v i.succ
  let s := v 0
  have hs : r^2 + s^2 ≠ 0 := by
    unfold r s
    rcases h with h|h <;> nlinarith [sq_pos_of_ne_zero h]
  let c := r • (1:Cl n) + s • generator i
  have he : line i v * c = (r^2+s^2) • (1:Cl n) := by
    rw [line_value]
    change (r • (1:Cl n) - s • generator i) * (r • 1 + s • generator i) = _
    simp only [sub_mul,mul_add,mul_smul_comm,smul_mul_assoc,one_mul,mul_one,gen_sq,smul_neg]
    module
  apply (inverse_pair (v := (r^2+s^2)⁻¹ • c) ?_).1
  rw [mul_smul_comm,he,inv_smul_smul₀ hs]

lemma line_separates (hn : 0 < n) (h : a ≠ x) : ∃ i : Fin n, IsUnit (line i (a-x)) := by
  have hv : ∃ i : Fin n, (a-x) i.succ ≠ 0 ∨ (a-x) 0 ≠ 0 := by
    by_contra! he
    apply sub_ne_zero.mpr h
    ext j
    refine Fin.cases ?_ (fun k => ?_) j
    · exact (he ⟨0,hn⟩).2
    · exact (he k).1
  obtain ⟨i,hi⟩ := hv
  exact ⟨i,line_unit i hi⟩

lemma wall_element (D : SmoothDomain (n+1)) (φ : Data n)
    (h : ∀ y ∈ D.inner, equation .left φ.val y) :
    inputLp D φ ∈ H D ∧ ∀ (y : W) (hy : y ∈ D.inner), testAt D hy (inputLp D φ) =
      encode n (φ.val y) := by
  let g := asData φ
  have hr (y) (_ : y ∈ closure D.inner) : ContDiffAt ℝ 1 g.val y := g.property.contDiffAt.of_le (by simp)
  have hl (y) (hy : y ∈ D.inner) : leftD (axes (n+1)) (coords (n+1) ∘ axes (n+1)) g.val y = 0 :=
    (equation_iff .left (φ.property.differentiable (by simp) y)).mp (h y hy)
  have he : inputLp D φ ∈ evenRegular D :=
    ⟨g.val,fun y => represent_even (φ.val y),hr,hl,inputLp_ae D φ⟩
  have hu := (even_trace_iff D (Nat.succ_pos _) _).mp (subset_closure he)
  exact ⟨(mem_H D _).mpr hu,fun y hy => (test_value hy hu.1).trans
    (extend_trace_field D (Nat.succ_pos _) (axes_frame _) hr hl (inputLp_ae D φ) hy)⟩

lemma wall_const (D : SmoothDomain (n+1)) (c : Cl n) :
    ∃ u ∈ H D, ∀ (y : W) (hy : y ∈ D.inner), testAt D hy u = encode n c :=
  ⟨_,wall_element D ⟨fun _ => c,contDiff_const⟩ (fun _ _ => by
    simp [equation,leftD,pd])⟩

lemma two_points (hn : 0 < n) (ha : a ∈ D.inner) (hx : x ∈ D.inner) (hne : a ≠ x) (c : Cl n) :
    ∃ u ∈ H D, testAt D ha u = encode n c ∧ testAt D hx u = 0 := by
  obtain ⟨i,hi⟩ := line_separates hn hne
  obtain ⟨u,hu,he⟩ := wall_const D (line i x)
  let φ : Data n := ⟨line i,(line i).contDiff⟩
  obtain ⟨hv,hv'⟩ := wall_element D φ (fun _ _ => line_left i _)
  let w := inputLp D φ - u
  let z := Ring.inverse (line i (a-x)) * c
  refine ⟨rightAction D (encode n z) w,H_action ((H D).sub_mem hv hu) (represent_even z),?_,?_⟩
  · rw [test_action,show w = inputLp D φ - u from rfl,map_sub,hv',he,← map_sub,← encode_mul]
    change encode n ((line i a - line i x) * z) = _
    rw [← map_sub,show z = Ring.inverse (line i (a-x)) * c from rfl,← mul_assoc,Ring.mul_inverse_cancel _ hi,one_mul]
  · unfold w
    rw [test_action,map_sub,hv',he,show φ.val x = line i x from rfl,sub_self,zero_mul]

end Para
end Szego.Geometry
