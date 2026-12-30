import SzegoDomain.SkewCancellation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Jump
open Szego.Model KS
variable {d : ℕ} {D : SmoothDomain d} {x p y : Space d} {r : ℝ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {f g : Space d → Ops d}

def cutLeft (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (sphereArea d)⁻¹ • ∫ y in away p r,
    cauchy (coords d) d p y * normalMatrix D y * f y ∂D.surfaceMeasure

def cutAdj (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (sphereArea d)⁻¹ • ∫ y in away p r,
    normalMatrix D p * cauchy (coords d) d y p * f y ∂D.surfaceMeasure

def cutSkew (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (sphereArea d)⁻¹ • ∫ y in away p r, kernelSum D 0 p y * f y ∂D.surfaceMeasure

def cutRight (D : SmoothDomain d) (j : Fin d) (r : ℝ) (f : V → Ops d) (p : V) :=
  rotate j (cutLeft D r (rotate j ∘ f) p)

def jumpLeft (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (1/2 : ℝ) • f p + cutLeft D r f p

def jumpAdj (D : SmoothDomain d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (1/2 : ℝ) • f p + cutAdj D r f p

def jumpRight (D : SmoothDomain d) (j : Fin d) (r : ℝ) (f : V → Ops d) (p : V) :=
  (1/2 : ℝ) • f p + cutRight D j r f p

lemma away_symm (x y : V) (r : ℝ) : x ∈ away y r ↔ y ∈ away x r := by
  change r < ‖x-y‖ ↔ r < ‖y-x‖
  rw [norm_sub_rev]

lemma trans_cauchy (p y : V) :
    Model.trans d (cauchy (coords d) d p y) = cauchy (coords d) d p y := by
  rw [cauchy,map_smul,transpose_coord]

lemma skew_difference (D : SmoothDomain d) (p y : V) :
    normalMatrix D p * cauchy (coords d) d y p -
    cauchy (coords d) d p y * normalMatrix D y = kernelSum D 0 p y := by
  rw [kernel_numerator,numerator,cauchy,cauchy,norm_sub_rev y p,← neg_sub p y,
    map_neg,smul_mul_assoc,mul_smul_comm,one_div,smul_add,neg_mul (coords d (p-y)),smul_neg,sub_neg_eq_add,add_comm]

end Szego.Geometry.Jump
