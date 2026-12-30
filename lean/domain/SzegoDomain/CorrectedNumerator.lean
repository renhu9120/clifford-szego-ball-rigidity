import SzegoDomain.DiagonalOrder

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {E : Type*} [NormedAddCommGroup E] [NormedSpace ℝ E]

def radiusSq (p : V × V) := ‖p.1-p.2‖^2

lemma radius_zero (d : ℕ) : QuadraticZero (radiusSq (d := d)) := by
  have hc : ContDiff ℝ ∞ (fun p : Space d × Space d => p.1-p.2) :=
    contDiff_fst.sub contDiff_snd
  refine ⟨hc.norm_sq ℝ,fun x => by simp [radiusSq],?_⟩
  intro x
  rw [show fderiv ℝ radiusSq (x,x) = _ from
    (hc.differentiable (by simp) (x,x)).hasFDerivAt.norm_sq.fderiv]
  simp

def smoothNormal (D : SmoothDomain d) (a : V → ℝ) (x : V) := a x • gradient D.ρ x

def corrected (D : SmoothDomain d) (a : V → ℝ) (p : V × V) :=
  coords d (p.1-p.2) * coords d (smoothNormal D a p.2) +
    coords d (smoothNormal D a p.1) * coords d (p.1-p.2) -
    (2*a p.1*(D.ρ p.1-D.ρ p.2)) • (1 : Ops d)

variable {a : Space d → ℝ}

lemma NormalFactor.smooth {a : V → ℝ} (h : NormalFactor D a) :
    ContDiff ℝ ∞ (smoothNormal D a) := h.1.smul D.contDiff_gradient

lemma NormalFactor.onWall (h : NormalFactor D a) :
    EqOn (smoothNormal D a) D.normal D.boundary := fun _ hx => h.2 _ hx

lemma corrected_wall (h : NormalFactor D a) {x y : V} (hx : x ∈ D.boundary)
    (hy : y ∈ D.boundary) : corrected D a (x,y) = numerator D x y := by
  simp only [corrected,numerator,normalMatrix,h.onWall hx,h.onWall hy,
    show D.ρ x = 0 from hx,show D.ρ y = 0 from hy,sub_zero,mul_zero,zero_smul]

lemma corrected_smooth (h : NormalFactor D a) : ContDiff ℝ ∞ (corrected D a) := by
  have hs := h.smooth
  have ht := h.1
  have hr := D.contDiff
  unfold corrected
  fun_prop

lemma pd_sum_pair {H : Type*} [NormedAddCommGroup H] [NormedSpace ℝ H] {x v : H} {f g : H → E}
    (hf : DifferentiableAt ℝ f x) (hg : DifferentiableAt ℝ g x) :
    pd v (fun y => f y + g y) x = pd v f x + pd v g x :=
  DFunLike.congr_fun (hf.hasFDerivAt.fun_add hg.hasFDerivAt).fderiv v

lemma corrected_zero (h : NormalFactor D a) : QuadraticZero (corrected D a) := by
  refine ⟨corrected_smooth h,fun _ => by simp [corrected],?_⟩
  intro x
  apply ContinuousLinearMap.ext
  intro v
  let X := fun p : V × V => coords d (p.1-p.2)
  let N := fun x => coords d (smoothNormal D a x)
  let g := fun p : V × V => 2*a p.1
  let f := fun p : V × V => D.ρ p.1 - D.ρ p.2
  let p := (x,x)
  have hX : HasFDerivAt X ((coords d).comp
      (ContinuousLinearMap.fst ℝ V V - ContinuousLinearMap.snd ℝ V V)) p :=
    (coords d).hasFDerivAt.comp p (hasFDerivAt_fst.fun_sub hasFDerivAt_snd)
  have hN : ContDiff ℝ ∞ N := (coords d).contDiff.comp h.smooth
  have hl := (hN.comp contDiff_fst).differentiable (by simp) p
  have hr := (hN.comp contDiff_snd).differentiable (by simp) p
  have hg : DifferentiableAt ℝ g p :=
    (differentiableAt_const _).mul ((h.1.comp contDiff_fst).differentiable (by simp) p)
  have hf := ((D.differentiable x).hasFDerivAt.comp (f := Prod.fst) p hasFDerivAt_fst).fun_sub
    ((D.differentiable x).hasFDerivAt.comp (f := Prod.snd) p hasFDerivAt_snd)
  have h0 : X p = 0 := by simp [X,p]
  have h1 : f p = 0 := sub_self _
  have h2 : pd v X p = coords d (v.1-v.2) := DFunLike.congr_fun hX.fderiv v
  have h3 : pd v f p = ⟪gradient D.ρ x,v.1-v.2⟫ := by
    rw [inner_sub_right,← D.fderiv_apply,← D.fderiv_apply]
    exact DFunLike.congr_fun hf.fderiv v
  have h4 : DifferentiableAt ℝ f p := hf.differentiableAt
  let A := fun q : V × V => X q * (N ∘ Prod.snd) q + (N ∘ Prod.fst) q * X q
  let B := fun q : V × V => (g q * f q) • (1 : Ops d)
  have ha : DifferentiableAt ℝ A p :=
    (hX.differentiableAt.mul hr).add (hl.mul hX.differentiableAt)
  have hb : DifferentiableAt ℝ B p := (hg.mul h4).smul (differentiableAt_const _)
  have he : pd v (corrected D a) p = pd v A p - pd v B p :=
    DFunLike.congr_fun (ha.hasFDerivAt.fun_sub hb.hasFDerivAt).fderiv v
  change pd v (corrected D a) p = 0
  rw [he]
  unfold A B
  rw [pd_sum_pair (hX.differentiableAt.fun_mul hr) (hl.fun_mul hX.differentiableAt),
    pd_mul hX.differentiableAt hr,pd_mul hl hX.differentiableAt,
    pd_smul (hg.fun_mul h4) (differentiableAt_const (1:Ops d)),pd_mul hg h4,h0,h1,h2,h3]
  simp only [zero_mul,mul_zero,zero_smul,add_zero,zero_add,Function.comp_apply,p,g,N]
  rw [cliff_anti (axes_frame d),smoothNormal,real_inner_comm,real_inner_smul_left,← mul_assoc,sub_self]

end KS
end Szego.Geometry
