import SzegoDomain.SmoothForcing

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace KS

variable {D : SmoothDomain d}

variable {K : Family d}

variable {a : Space d → ℝ}

variable {v : OperatorWall D} {x : Space d}

def normalData (h : NormalFactor D a) (f : Ambient d) : Ambient d :=
  normalAmbient h * f

def sourceNumer (h : NormalFactor D a) (f : Ambient d) (p : V × V) :=
  coords d (p.2-p.1) * (normalAmbient h).val p.2 *
    ((normalData h f).val p.2 - (normalData h f).val p.1)

lemma source_zero (h : NormalFactor D a) (f : Ambient d) : QuadraticZero (sourceNumer h f) := by
  let A := fun p : V × V => coords d (p.2-p.1) * (normalAmbient h).val p.2
  let B := fun p : V × V => (normalData h f).val p.2 - (normalData h f).val p.1
  have ha : ContDiff ℝ ∞ A :=
    ((coords d).contDiff.comp (contDiff_snd.sub contDiff_fst)).mul
      ((normalAmbient h).reg.comp contDiff_snd)
  have hb : ContDiff ℝ ∞ B :=
    ((normalData h f).reg.comp contDiff_snd).sub ((normalData h f).reg.comp contDiff_fst)
  refine ⟨ha.mul hb,fun x => ?_,fun x => ?_⟩
  · simp [sourceNumer]
  · apply ContinuousLinearMap.ext
    intro v
    have hp := pd_mul (ha.differentiable (by simp) (x,x)) (hb.differentiable (by simp) (x,x)) v
    change pd v (fun p => A p * B p) (x,x) = 0
    rw [hp,show A (x,x) = 0 by simp [A],show B (x,x) = 0 by simp [B],
      zero_mul,mul_zero,add_zero]

def sourceFamily (h : NormalFactor D a) (f : Ambient d) : Family d :=
  fun t => regularPower (-(d:ℝ)/2) t (sourceNumer h f)

lemma source_weak (h : NormalFactor D a) (f : Ambient d) : WeakFamily d (sourceFamily h f) :=
  .core _ (source_zero h f)

lemma source_value (h : NormalFactor D a) (f : Ambient d) {y : V}
    (hy : y ∈ D.boundary) (hn : x ≠ y) :
    sourceFamily h f 0 (x,y) =
      cauchy (coords d) d x y * (f.val y - normalMatrix D y * (normalData h f).val x) := by
  have he : (normalAmbient h).val y = normalMatrix D y := congrArg (coords d) (h.onWall hy)
  have hg : (normalData h f).val y = normalMatrix D y * f.val y := congrArg (· * f.val y) he
  simp only [sourceFamily,regularPower,radiusSq,add_zero,sourceNumer,he,hg,
    weight_power (norm_pos_iff.mpr (sub_ne_zero.mpr hn.symm)),norm_sub_rev x y,cauchy,one_div,
    smul_mul_assoc]
  rw [mul_assoc (coords d (y-x)),mul_sub,← mul_assoc (normalMatrix D y),
    Pole.normal_sq D hy,one_mul]

def oneField (d : ℕ) : Ambient d := ⟨fun _ => 1,contDiff_const⟩

def projectedSource (h : NormalFactor D a) (hd : 2 ≤ d) (f : Ambient d) :=
  ((-(1:ℝ)) • ((normalAmbient h).wall D *
    (source_weak h f).op D hd 0 le_rfl ((oneField d).wall D)) : WallMap D)

lemma projectedSource_reg (h : NormalFactor D a) (hd : 2 ≤ d) (f : Ambient d) :
    Approximable h (projectedSource h hd f) :=
  (((source_weak h f).constant_action h hd (oneField d)).left (normalAmbient h)).scale _

lemma source_integral (h : NormalFactor D a) (hd : 2 ≤ d) (f : Ambient d)
    (hv : (v : V → Ops d) =ᶠ[ae D.surfaceMeasure] f.val) (hx : x ∈ D.boundary) :
    projectedSource h hd f ⟨x,hx⟩ = -(normalMatrix D x *
      ∫ y, cauchy (coords d) d x y * (v y - normalMatrix D y * (normalData h f).val x)
        ∂D.surfaceMeasure) := by
  have he : (normalAmbient h).wall D ⟨x,hx⟩ = normalMatrix D x := congrArg (coords d) (h.onWall hx)
  have hneg (u : Ops d) : (-1:ℝ) • u = -u := by ext v i;simp
  rw [projectedSource,ContinuousMap.smul_apply,hneg,ContinuousMap.mul_apply,he,
    WeakFamily.op_apply,applyKernel]
  congr 2
  apply integral_congr_ae
  filter_upwards [hv,D.ae_mem_boundary,(smooth_surface D hd).nonatomic x
    (by rwa [D.frontier_inner])] with y hy hw hn
  rw [hy,zeroOff_on _ hw,show (oneField d).wall D ⟨y,hw⟩ = 1 from rfl,mul_one]
  exact source_value h f hw hn

end KS
end Szego.Geometry
