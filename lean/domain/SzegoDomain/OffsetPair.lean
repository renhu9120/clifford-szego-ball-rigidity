import SzegoDomain.OffsetBound

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

variable {D : SmoothDomain d} {r t : ℝ} {x y : Space d}

def errorFactor (d : ℕ) (r : ℝ) := (d:ℝ)*(16*(2*r)⁻¹)*3^d + 3^d*r⁻¹

theorem offset_error (s : Rolling D.inner D.normal r) (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) (ht : 0 < t) (hr : t < r) :
    ‖shiftError D t x y‖ ≤ errorFactor d r * approxKernel t x y * ‖x-y‖ := by
  have h1 := offset_diff_le s hx hy ht hr
  have h2 := offset_diff_le s hy hx ht hr
  rw [approx_symm t y x] at h2
  have h3 := (abs_le.mpr ⟨show -((d * (16 * (2*r)⁻¹) * 3^d) * approxKernel t x y) ≤
    qdist D t x y - qdist D t y x by linarith,h1⟩)
  have hl := s.normal_lip (show x ∈ frontier D.inner by rwa [D.frontier_inner])
    (show y ∈ frontier D.inner by rwa [D.frontier_inner])
  have hnn := approx_nn ht x y
  have h4 := shift_mass_bounds s hx hy ht hr
  unfold shiftError
  refine (norm_add_le _ _).trans ?_
  rw [norm_smul,norm_smul,Real.norm_eq_abs,Real.norm_of_nonneg (hnn.trans h4.1)]
  have e := mul_le_mul_of_nonneg_right h3 (norm_nonneg (x-y))
  have b := mul_le_mul h4.2 hl (norm_nonneg _) (by positivity)
  unfold errorFactor
  linarith

def offPair (D : SmoothDomain d) (t : ℝ) (x y : V) (u v : Ops d) :=
  ⟪flatten d u,flatten d ((coords d (shiftVector D t x y) * normalMatrix D y) * v)⟫

def offOther (D : SmoothDomain d) (t : ℝ) (x y : V) (u v : Ops d) :=
  ⟪flatten d (normalMatrix D x * u),flatten d (coords d (shiftVector D t x y) * v)⟫

lemma offset_pair_eq (D : SmoothDomain d) (t : ℝ) (x y : V) (hy : y ∈ D.boundary)
    (u v : Ops d) :
    offPair D t x y u v + offOther D t y x v u =
    shiftMass D t x y * ⟪flatten d u,flatten d v⟫ +
      ⟪flatten d u,flatten d ((coords d (shiftError D t x y) * normalMatrix D y) * v)⟫ := by
  have hn : normalMatrix D y * normalMatrix D y = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,one_pow,one_smul]
  unfold offPair offOther
  rw [real_inner_comm _ (flatten d (normalMatrix D y * v)),left_adjoint,transpose_coord,
    ← mul_assoc (coords d (shiftVector D t y x)),← inner_add_right,← map_add,← add_mul,
    ← add_mul,← map_add,shift_decomposition,map_add,map_smul,add_mul,smul_mul_assoc]
  rw [show coords d (D.normal y) = normalMatrix D y from rfl,hn,add_mul,
    smul_mul_assoc,one_mul,map_add,map_smul,inner_add_right,inner_smul_right]

def operatorFactor (d : ℕ) := ‖flatten d‖ * ‖coords d‖ * ‖coords d‖ * ‖assemble d‖

lemma shift_action_bound (D : SmoothDomain d) {y : V} (hy : y ∈ D.boundary)
    (z : V) (v : Ops d) :
    ‖flatten d ((coords d z * normalMatrix D y) * v)‖ ≤ operatorFactor d * ‖z‖ * ‖flatten d v‖ := by
  have hv := (assemble d).le_opNorm (flatten d v)
  rw [assemble_flatten] at hv
  have hn : ‖normalMatrix D y‖ ≤ ‖coords d‖ := by
    have he := (coords d).le_opNorm (D.normal y)
    rwa [D.norm_normal_of_mem_boundary hy,mul_one] at he
  refine ((flatten d).le_opNorm _).trans ?_
  calc
    _ ≤ ‖flatten d‖ * ((‖coords d‖ * ‖z‖ * ‖coords d‖) * (‖assemble d‖ * ‖flatten d v‖)) := by
      apply mul_le_mul_of_nonneg_left _ (norm_nonneg _)
      exact (norm_mul_le _ _).trans (mul_le_mul
        ((norm_mul_le _ _).trans (mul_le_mul ((coords d).le_opNorm _) hn
          (norm_nonneg _) (by positivity))) hv (norm_nonneg _) (by positivity))
    _ = _ := by unfold operatorFactor;ring


lemma paired_lower {E : Type*} [NormedAddCommGroup E] [InnerProductSpace ℝ E]
    (u v : E) {P m z L C B : ℝ} (hp : 0 ≤ P) (hl : 0 ≤ L)
    (hc : 0 ≤ C) (hb : 0 ≤ B) (hlo : 2*P ≤ m) (hhi : m ≤ 2*B*P)
    (he : |z| ≤ C*P*L*‖u‖*‖v‖) :
    P*‖u‖^2 ≤ m*⟪u,v⟫ + z + (B+C)*P*(‖u-v‖^2 + L*(‖u‖^2+‖v‖^2)) := by
  have hv := mul_le_mul_of_nonneg_left
    (show ‖u‖*‖v‖ ≤ ‖u‖^2 + ‖v‖^2 by nlinarith [sq_nonneg (‖u‖-‖v‖)])
    (show 0 ≤ C*P*L by positivity)
  have hz := (neg_le_abs z).trans he
  rw [real_inner_eq_norm_mul_self_add_norm_mul_self_sub_norm_sub_mul_self_div_two]
  linarith only [hz,hv,mul_le_mul_of_nonneg_right hlo (sq_nonneg ‖u‖),
    mul_nonneg (show 0 ≤ m by linarith) (sq_nonneg ‖v‖),
    mul_le_mul_of_nonneg_right hhi (sq_nonneg ‖u-v‖),
    show 0 ≤ C*P*‖u-v‖^2 by positivity,show 0 ≤ B*P*L*(‖u‖^2+‖v‖^2) by positivity]

def comparisonFactor (d : ℕ) (r : ℝ) := 3^d + operatorFactor d * errorFactor d r

def offsetEnergy (D : SmoothDomain d) (h : OperatorWall D) (t : ℝ) (p : V × V) :=
  offPair D t p.1 p.2 (h p.1) (h p.2) + offOther D t p.2 p.1 (h p.2) (h p.1)

theorem offset_comparison (s : Rolling D.inner D.normal r) (ht : 0 < t) (hr : t < r)
    (h : OperatorWall D) :
    SymmetricComparison D t (comparisonFactor d r) (toHilbert D h) (offsetEnergy D h t) := by
  have hR := s.pos
  have hn : 0 ≤ operatorFactor d := by unfold operatorFactor;positivity
  have he : 0 ≤ errorFactor d r := by unfold errorFactor;positivity
  filter_upwards [ae_walls D,Measure.quasiMeasurePreserving_fst.ae ((flatten d).coeFn_compLpL h),
    Measure.quasiMeasurePreserving_snd.ae ((flatten d).coeFn_compLpL h)] with p hp hx hy
  obtain ⟨x,y⟩ := p
  obtain ⟨h₁,h₂⟩ := hp
  change toHilbert D h x = flatten d (h x) at hx
  change toHilbert D h y = flatten d (h y) at hy
  simp only [pWeight,sqSize,offsetEnergy,hx,hy,comparisonFactor,offset_pair_eq D t x y h₂]
  obtain ⟨a,b⟩ := shift_mass_bounds s h₁ h₂ ht hr
  have e := shift_mass_bounds s h₂ h₁ ht hr
  rw [approx_symm t y x] at e
  have hh := approx_nn ht x y
  apply paired_lower _ _ hh (norm_nonneg _) (mul_nonneg hn he) (by positivity)
    (by unfold shiftMass;linarith [e.1]) (by unfold shiftMass;linarith [e.2])
  refine (abs_real_inner_le_norm _ _).trans ?_
  have hZ := shift_action_bound D h₂ (shiftError D t x y) (h y)
  refine (mul_le_mul_of_nonneg_left hZ (norm_nonneg _)).trans ?_
  have hE := offset_error s h₁ h₂ ht hr
  calc
    _ ≤ ‖flatten d (h x)‖ * (operatorFactor d *
      (errorFactor d r * approxKernel t x y * ‖x-y‖) * ‖flatten d (h y)‖) := by gcongr
    _ = _ := by ring

end Szego.Geometry
