import SzegoDomain.ComplexPlaneEstimate

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

def bell (hp : p ∈ Ω.inner) (c : ℂ) (x : E) :=
  closed Ω hp x - fromC c * wallL hp x

def bellValue (hp : p ∈ Ω.inner) (c : ℂ) := numberL ∘ bell hp c

def tangent (Ω : SmoothDomain 2) (x : E) := point (Complex.I * point.symm (Ω.normal x))

def curvature (Ω : SmoothDomain 2) (x : E) :=
  ⟪tangent Ω x,fderiv ℝ Ω.normal x (tangent Ω x)⟫

lemma bell_eval (hp : p ∈ Ω.inner) (c : ℂ) (x : E) :
    bellValue hp c x = S hp (point.symm x) - c * L hp (point.symm x) := by
  change number (closed Ω hp x - fromC c * wallL hp x) = _
  rw [map_sub,map_mul,number_fromC,wallL_number,S,value_point]

lemma normal_norm (hx : x ∈ Ω.boundary) : ‖point.symm (Ω.normal x)‖ = 1 := by
  rw [LinearIsometryEquiv.norm_map,Ω.norm_normal_of_mem_boundary hx]

lemma tangent_norm (hx : x ∈ Ω.boundary) : ‖tangent Ω x‖ = 1 := by
  rw [tangent,LinearIsometryEquiv.norm_map,norm_mul,normal_norm hx,Complex.norm_I,one_mul]

lemma tangent_perp (Ω : SmoothDomain 2) (x : E) : ⟪tangent Ω x, Ω.normal x⟫ = 0 := by
  rw [← point.symm.inner_map_map,tangent,LinearIsometryEquiv.symm_apply_apply,
    real_inner_comm,real_inner_eq_re_inner ℂ,RCLike.inner_apply,mul_assoc,Complex.mul_conj']
  change (Complex.I * (↑‖point.symm (Ω.normal x)‖:ℂ)^2).re = 0
  rw [← Complex.ofReal_pow,Complex.I_mul_re,Complex.ofReal_im,neg_zero]

lemma unimodular {c : ℂ} (hc : ‖c‖ = 1) : c * conj c = 1 := by
  rw [Complex.mul_conj',hc,Complex.ofReal_one,one_pow]

theorem bell_boundary (hp : p ∈ Ω.inner) {c : ℂ} (hc : ‖c‖ = 1) (hx : x ∈ Ω.boundary) :
    point.symm (Ω.normal x) * bellValue hp c x = -c * conj (bellValue hp c x) := by
  rw [bell_eval,boundary_complex hp hx,map_sub,map_mul,map_mul,starRingEnd_self_apply,
    starRingEnd_self_apply]
  let n := point.symm (Ω.normal x)
  let z := S hp (point.symm x)
  have hn := unimodular (normal_norm hx)
  change n * (z-c*(conj z * conj n)) = -c * (conj z - conj c * (z*n))
  calc
    _ = n*z - c*conj z*(n*conj n) := by ring
    _ = n*z - c*conj z := by rw [show n*conj n = 1 from hn,mul_one]
    _ = -c * conj z + (c * conj c)*(z*n) := by rw [unimodular hc];ring
    _ = _ := by ring

theorem bell_boundary_sq (hp : p ∈ Ω.inner) {c : ℂ} (hc : ‖c‖ = 1) (hx : x ∈ Ω.boundary) :
    point.symm (Ω.normal x) * bellValue hp c x ^ 2 =
      -c * (‖bellValue hp c x‖:ℂ)^2 := by
  rw [sq,← mul_assoc,bell_boundary hp hc hx,mul_assoc,Complex.conj_mul']


end Szego.Geometry.Para.Plane
