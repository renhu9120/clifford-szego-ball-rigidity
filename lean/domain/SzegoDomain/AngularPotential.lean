import SzegoDomain.RadialPerturbation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Angular
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

lemma lap_sum {f g : V → ℝ} (hf : solvesLaplace f x) (hg : solvesLaplace g x) :
    solvesLaplace (fun y => f y + g y) x := by
  refine ⟨hf.1.add hg.1,?_⟩
  rw [lap_add hf.1 hg.1,hf.2,hg.2,add_zero]

lemma lap_number (c : ℝ) : solvesLaplace (fun _ => c) x :=
  ⟨contDiffAt_const,by unfold lap pd; simp⟩

lemma lap_scale {f : V → ℝ} (c : ℝ) (hf : solvesLaplace f x) :
    solvesLaplace (fun y => c*f y) x :=
  Para.solves_map (ContinuousLinearMap.mul ℝ ℝ c) hf

lemma scalar_product (x y : V) : realEntry (coords 2 x * coords 2 y) = ⟪x,y⟫ := by
  have he : realEntry 1 = 1 := by
    change (Pi.single (fun _ : Fin 2 => false) (1:ℝ) : Model.Spin 2) (fun _ => false) = 1
    exact Pi.single_eq_same _ _
  have h1 (u : Ops 2) : realEntry (Model.trans 2 u) = realEntry u :=
    trans_entry u (fun _ => false) (fun _ => false)
  have h := congrArg realEntry (cliff_anti (axes_frame 2) x y)
  have hh := h1 (coords 2 x * coords 2 y)
  rw [transpose_mul,transpose_coord,transpose_coord] at hh
  rw [map_add,map_smul,he,smul_eq_mul,hh] at h
  linarith

def barrierKernel (D : SmoothDomain 2) (r : ℝ) (x y : V) :=
  ⟪D.normal y,y-x⟫ / ‖y-x‖^2 + 1/(2*r)

def potential (D : SmoothDomain 2) (r : ℝ) (S : Set V) (x : V) :=
  ∫ y in S, barrierKernel D r x y ∂D.surfaceMeasure

lemma kernel_cont (hx : x ∈ D.inner) (r : ℝ) :
    ContinuousOn (barrierKernel D r x) D.boundary := by
  have hc : ContinuousOn D.normal D.boundary := D.continuousOn_normal.mono (fun y hy => D.gradient_ne_zero y hy)
  have ht : ContinuousOn (fun y : V => y-x) D.boundary := continuousOn_id.sub continuousOn_const
  exact ((hc.inner ht).div (ht.norm.pow _) (fun y hy => pow_ne_zero _ (norm_ne_zero_iff.mpr
    (sub_ne_zero.mpr (fun e => (show D.ρ x < 0 from hx).ne (e ▸ hy)))))).add continuousOn_const

lemma potential_layer (hx : x ∈ D.inner) (r : ℝ) (hs : MeasurableSet S) :
    potential D r S x = realEntry (layer D (coords 2) (S.indicator (normalMatrix D)) x)
      + (∫ _ in S, (1/(2*r):ℝ) ∂D.surfaceMeasure) := by
  have hc := (wall_l2 D (f := cauchy (coords 2) 2 x) (fun _ hy =>
    (cauchy_smooth _ (show _ ≠ x from fun e => (show D.ρ x < 0 from hx).ne (e ▸ hy))).continuousAt.continuousWithinAt))
  have hn := ((normal_bounded D).mono_exponent (by norm_num : (2:ENNReal) ≤ ⊤))
  have ht := hc.integrable_mul hn
  let K (y : V) := cauchy (coords 2) 2 x y * normalMatrix D y
  have he : (fun y => cauchy (coords 2) 2 x y * S.indicator (normalMatrix D) y) = S.indicator K := by
    funext y
    by_cases hy : y ∈ S <;> simp [hy,K]
  rw [layer,he,integral_indicator hs,← realEntry.integral_comp_comm
    (show IntegrableOn K S D.surfaceMeasure from ht.integrableOn),
    ← integral_add (realEntry.integrable_comp (show IntegrableOn K S D.surfaceMeasure from ht.integrableOn)) (integrable_const _)]
  apply integral_congr_ae
  exact Eventually.of_forall fun y => by
    simp only [barrierKernel,K,cauchy,normalMatrix,smul_mul_assoc,map_smul,scalar_product,
      smul_eq_mul,div_eq_mul_inv]
    rw [real_inner_comm,mul_comm (‖y-x‖^2)⁻¹]

theorem potential_harmonic (hx : x ∈ D.inner) (r : ℝ) (hs : MeasurableSet S) :
    solvesLaplace (potential D r S) x := by
  let f := S.indicator (normalMatrix D)
  have hi : Integrable f D.surfaceMeasure :=
    ((normal_bounded D).integrable (by norm_num)).indicator hs
  have hu (y) (hy : y ∈ D.inner) := layer_inner D (by decide) (axes_frame 2) hi hy
  let H := layer D (coords 2) f
  have hc : ContDiffAt ℝ 2 H x := (hu _ hx).1.of_le (by simp)
  have hh : solvesLaplace H x :=
    ⟨hc,harmonic_of_left D.isOpen_inner (axes_frame 2) (fun y hy => (hu _ hy).2) hx hc⟩
  have he := lap_sum (Para.solves_map realEntry hh)
    (lap_number (∫ _ in S, (1/(2*r):ℝ) ∂D.surfaceMeasure))
  have hw : potential D r S =ᶠ[𝓝 x] fun y =>
      realEntry (H y) + (∫ _ in S, (1/(2*r):ℝ) ∂D.surfaceMeasure) :=
    eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => potential_layer hy _ hs
  exact ⟨he.1.congr_of_eventuallyEq hw,(lap_congr hw).trans he.2⟩


end Szego.Geometry.Angular
