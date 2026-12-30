import SzegoDomain.LayerTangents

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

def normalAmbient (h : NormalFactor D a) : Ambient d :=
  ⟨_,(coords d).contDiff.comp h.smooth⟩

def axisAmbient (j : Fin d) : Ambient d :=
  ⟨fun _ => coords d (axes d j),contDiff_const⟩

def transfer (h : NormalFactor D a) (v : ArrayWall D) (i : Fin d) : WallMap D :=
  (normalAmbient h).wall D * (∑ j, (axisAmbient j).wall D * v j i)

lemma transfer_approx (h : NormalFactor D a) {v : ArrayWall D} (i : Fin d)
    (hv : ∀ i j, Approximable h (v i j)) : Approximable h (transfer h v i) :=
  ((normalAmbient h).approx h).mul (Approximable.sum _ (fun j =>
    ((axisAmbient j).approx h).mul (hv j i)))

lemma transfer_value (h : NormalFactor D a) (v : ArrayWall D) (i : Fin d)
    {y : V} (hy : y ∈ D.boundary) :
    normalMatrix D y * zeroOff D (transfer h v i) y =
      ∑ j, coords d (axes d j) * zeroOff D (v j i) y := by
  have hn : (normalAmbient h).wall D ⟨y,hy⟩ = normalMatrix D y :=
    congrArg (coords d) (h.onWall hy)
  have hsq : normalMatrix D y * normalMatrix D y = 1 := by
    rw [normalMatrix,cliff_sq (axes_frame d),D.norm_normal_of_mem_boundary hy,one_pow,one_smul]
  rw [zeroOff_on _ hy,transfer,ContinuousMap.mul_apply,hn,← mul_assoc,hsq,one_mul]
  simp only [ContinuousMap.sum_apply,ContinuousMap.mul_apply,zeroOff_on _ hy]
  rfl

def wallLayer (D : SmoothDomain d) (u : WallMap D) :=
  layer D (coords d) (fun y => normalMatrix D y * zeroOff D u y)

lemma wallLayer_raw (D : SmoothDomain d) (u : WallMap D) :
    wallLayer D u = rawCauchy D (zeroOff D u) := by
  unfold wallLayer layer rawCauchy
  simp only [mul_assoc]

lemma wallLayer_int (D : SmoothDomain d) (u : WallMap D) :
    Integrable (fun y => normalMatrix D y * zeroOff D u y) D.surfaceMeasure := by
  have hn : ContinuousOn (normalMatrix D) D.boundary :=
    (coords d).continuous.comp_continuousOn
      (D.continuousOn_normal.mono fun _ hy => D.gradient_ne_zero _ hy)
  exact D.integrable_of_continuousOn (hn.mul (zeroOff_cont D u))

lemma wallLayer_reg (D : SmoothDomain d) (u : WallMap D) {x : V} (hx : x ∉ D.boundary) :
    ContDiffAt ℝ ∞ (wallLayer D u) x := (layer_reg_pd D (wallLayer_int D u) hx 0).1

theorem transfer_pd (h : NormalFactor D a) (hd : 0 < d)
    {u : WallMap D} {v : ArrayWall D} {f : ℕ → Ambient d}
    (hu : Tendsto (fun n => (f n).wall D) atTop (𝓝 u))
    (hv : ∀ j i, Tendsto (fun n => tanArray h (f n) j i) atTop (𝓝 (v j i)))
    (i : Fin d) {x : V} (hx : x ∉ D.boundary) :
    pd (axes d i) (wallLayer D u) x = wallLayer D (transfer h v i) x := by
  obtain ⟨G,hg,he⟩ := wall_test_field D hx
  let J := fun (j : Fin d) (y : V) => G y * coords d (axes d j)
  let H := fun j => along (tangent (smoothNormal D a) j i) (J j)
  have hj (j) : ContDiff ℝ ∞ (J j) := hg.mul contDiff_const
  have hh (j) : ContDiff ℝ ∞ (H j) := along_smooth (tangent_smooth h.smooth j i) (hj j)
  have hb (j) : wallPair D (H j) u = -wallPair D (J j) (v j i) :=
    test_ibp h u (v j i) hu j i (hv j i) (hj j)
  have h1 : pd (axes d i) (wallLayer D u) x = -∑ j, wallPair D (H j) u := by
    rw [wallLayer,(layer_reg_pd D (wallLayer_int D u) hx _).2]
    unfold wallPair
    rw [← integral_finsetSum _ (f := fun j y => H j y * zeroOff D u y) (fun j _ => D.integrable_of_continuousOn
      ((hh j).continuous.continuousOn.mul (zeroOff_cont D u))),← integral_neg]
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary] with y hy
    have hn : x ≠ y := fun e => hx (e.symm ▸ hy)
    have hr := cauchy_right (axes_frame d) hd hn.symm
    have hr' : rightD (axes d) (coords d ∘ axes d) G y = 0 := by
      unfold rightD pd
      rw [(he y hy).fderiv_eq]
      exact hr
    have hp : ∑ j, H j y = pd (axes d i) G y * coords d (smoothNormal D a y) :=
      normal_pd (hg.differentiable (by simp) y) hr' i
    have hm (z w : Ops d) : -z * w = -(z*w) := by ext p i; rfl
    rw [← Finset.sum_mul,hp,h.onWall hy,pair_swap_pd hd hn,hm,mul_assoc]
    unfold pd
    rw [(he y hy).fderiv_eq]
    rfl
  rw [h1]
  simp_rw [hb,Finset.sum_neg_distrib,neg_neg]
  unfold wallPair wallLayer layer
  rw [← integral_finsetSum _ (f := fun j y => J j y * zeroOff D (v j i) y) (fun j _ => D.integrable_of_continuousOn
    ((hj j).continuous.continuousOn.mul (zeroOff_cont D (v j i))))]
  apply integral_congr_ae
  filter_upwards [D.ae_mem_boundary] with y hy
  rw [transfer_value h v i hy,Finset.mul_sum]
  simp only [J,(he y hy).self_of_nhds,mul_assoc]

end KS
end Szego.Geometry
