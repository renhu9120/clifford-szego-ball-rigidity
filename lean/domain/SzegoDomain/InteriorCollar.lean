import SzegoDomain.InverseGrowth

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}

structure Collar (D : SmoothDomain d) where
  a : Space d → ℝ
  radius : ℝ
  pos : 0 < radius
  reg : ContDiff ℝ ∞ a
  eq : ∀ x, |D.ρ x| ≤ radius → a x = ‖gradient D.ρ x‖⁻¹ ∧ gradient D.ρ x ≠ 0

lemma has_collar (D : SmoothDomain d) : Nonempty (Collar D) := by
  obtain ⟨r,hr,_,c,hc,h⟩ := D.exists_collar
  let χ : ContDiffBump (0:ℝ) := ⟨r/4,r/2,by positivity,by linarith⟩
  let a := fun x => χ (D.ρ x) * ‖gradient D.ρ x‖⁻¹
  constructor
  refine ⟨a,r/4,by positivity,contDiff_iff_contDiffAt.mpr ?_,?_⟩
  · intro x
    by_cases hx : |D.ρ x| ≤ r
    · have hχ : ContDiff ℝ ∞ χ := χ.contDiff
      have hg : gradient D.ρ x ≠ 0 := norm_pos_iff.mp (hc.trans_le (h x hx))
      exact (hχ.comp D.contDiff).contDiffAt.mul
        ((D.contDiff_gradient.contDiffAt.norm ℝ hg).inv (norm_ne_zero_iff.mpr hg))
    · refine (contDiffAt_const (c := (0:ℝ))).congr_of_eventuallyEq ?_
      filter_upwards [(isOpen_lt continuous_const D.continuous.abs).mem_nhds
        (show x ∈ {y | r < |D.ρ y|} from lt_of_not_ge hx)] with y hy
      have he : χ (D.ρ y) = 0 := χ.zero_of_le_dist (by
        rw [Real.dist_eq,sub_zero];change r/2 ≤ _;linarith [show r < |D.ρ y| from hy])
      unfold a
      rw [he,zero_mul]
  · intro x hx
    have he : χ (D.ρ x) = 1 := χ.one_of_mem_closedBall (by
      rw [mem_closedBall,Real.dist_eq,sub_zero];exact hx)
    unfold a
    rw [he,one_mul]
    exact ⟨rfl,norm_pos_iff.mp (hc.trans_le (h x (by linarith)))⟩

namespace Collar
variable (s : Collar D)

def flow (s : Collar D) (y : V) := (s.a y)^2 • gradient D.ρ y
def symbol (s : Collar D) (y : V) := coords d (s.flow y)

lemma flow_reg : ContDiff ℝ ∞ s.flow := (s.reg.pow 2).smul D.contDiff_gradient
lemma symbol_reg : ContDiff ℝ ∞ s.symbol := (coords d).contDiff.comp s.flow_reg

lemma flow_one (hx : |D.ρ x| ≤ s.radius) : fderiv ℝ D.ρ x (s.flow x) = 1 := by
  obtain ⟨he,hg⟩ := s.eq _ hx
  rw [flow,map_smul,← inner_gradient_left,real_inner_self_eq_norm_sq,he,smul_eq_mul,inv_pow,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg))]

lemma symbol_one (hx : |D.ρ x| ≤ s.radius) :
    coords d (gradient D.ρ x) * s.symbol x = 1 := by
  obtain ⟨he,hg⟩ := s.eq _ hx
  rw [symbol,flow,map_smul,mul_smul_comm,cliff_sq (axes_frame d),he,inv_pow,smul_smul,
    inv_mul_cancel₀ (pow_ne_zero 2 (norm_ne_zero_iff.mpr hg)),one_smul]

lemma normal (hx : |D.ρ x| ≤ s.radius) : smoothNormal D s.a x = D.normal x := by
  rw [smoothNormal,(s.eq _ hx).1]
  rfl

lemma factor : NormalFactor D s.a :=
  ⟨s.reg,fun y hy => s.normal (by rw [show D.ρ y = 0 from hy,abs_zero];exact s.pos.le)⟩

end Collar

structure Level (D P : SmoothDomain d) (t : ℝ) : Prop where
  pos : 0 < t
  eq : P.ρ = fun x => D.ρ x + t

lemma Level.inside (l : Level D P t) : closure P.inner ⊆ D.inner := by
  rw [P.closure_inner,l.eq]
  intro y hy
  exact lt_of_lt_of_le (lt_add_of_pos_right _ l.pos) hy

lemma Level.wall (l : Level D P t) (hx : x ∈ P.boundary) : D.ρ x = -t := by
  change P.ρ x = 0 at hx
  rw [l.eq] at hx
  exact eq_neg_of_add_eq_zero_left hx

lemma Level.weight (l : Level D P t) (hx : x ∈ P.inner) : |P.ρ x| ≤ |D.ρ x| := by
  rw [abs_of_neg (show P.ρ x < 0 from hx),abs_of_neg (show D.ρ x < 0 from l.inside
    (subset_closure hx)),l.eq]
  exact neg_le_neg (le_add_of_nonneg_right l.pos.le)

lemma Level.grad (l : Level D P t) (x : V) : gradient P.ρ x = gradient D.ρ x := by
  unfold gradient
  rw [l.eq,((D.differentiable x).hasFDerivAt.add_const t).fderiv]

def PolyBound (D : SmoothDomain d) (g : V → Ops d) (m : ℕ) :=
  ∃ C : ℝ, 0 ≤ C ∧ ∀ x ∈ D.inner, |D.ρ x|^m * ‖g x‖ ≤ C

def SmoothTest (D : SmoothDomain d) (F : V → Ops d) := ContDiffOn ℝ ∞ F (closure D.inner)

def RightTest (D : SmoothDomain d) (g : V → Ops d) : Prop :=
  ∀ x ∈ D.inner, ContDiffAt ℝ 1 g x ∧ rightD (axes d) (coords d ∘ axes d) g x = 0

end KS
end Szego.Geometry
