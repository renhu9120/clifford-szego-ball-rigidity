import SzegoDomain.FluxVanish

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
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

lemma Exhaustion.neighborhood (hq : Exhaustion D a Q) {p : V → Prop}
    (hp : ∀ x ∈ D.boundary, ∀ᶠ y in 𝓝 x, p y) :
    ∀ᶠ i in atTop, ∀ y ∈ (Q i).boundary, p y := by
  let U := interior {y | p y}
  have hc : IsCompact (closure D.inner \ U) :=
    D.isCompact_closure_inner.diff isOpen_interior
  have hs : closure D.inner \ U ⊆ ⋃ i, (Q i).inner := by
    rw [hq.cover]
    intro y hy
    by_contra he
    have hb : y ∈ D.boundary := by
      rw [← D.frontier_inner,D.isOpen_inner.frontier_eq]
      exact ⟨hy.1,he⟩
    exact hy.2 (mem_interior_iff_mem_nhds.mpr (hp y hb))
  obtain ⟨N,hN⟩ := hc.elim_directed_cover _ (fun i => (Q i).isOpen_inner) hs hq.mono.directed_le
  filter_upwards [eventually_ge_atTop N] with i hi
  intro y hy
  have hx := hq.inside i (wall_closure (Q i) hy)
  suffices y ∈ U from interior_subset this
  by_contra hn
  have h : y ∈ (Q i).inner := hq.mono hi (hN ⟨subset_closure hx,hn⟩)
  exact (show (Q i).ρ y < 0 from h).ne hy

lemma harmonic_closure (s : Collar D) (hd : 2 ≤ d) (u : WallMap D) (hu : Approximable s.factor u)
    (g : traceSpace D (coords d)) (he : zeroOff D u =ᶠ[ae D.surfaceMeasure] g.val) :
    ∃ G : V → Ops d, SmoothTest D G ∧ EqOn G (hardyField D (coords d) g) D.inner ∧
      EqOn G (zeroOff D u) D.boundary := by
  have hd' : 0 < d := by omega
  have hr : RegularLayer s.factor (hardyField D (coords d) g) := by
    refine ⟨u,hu,fun x hx => ?_,fun x _ => ?_⟩
    · rw [wallLayer_raw,raw_outside D hd' he hx]
    · rw [wallLayer_raw,raw_inside D hd' he,inv_smul_smul₀ (sphereArea_pos hd').ne']
  let G := glued D g (zeroOff D u)
  have hi : EqOn G (hardyField D (coords d) g) D.inner := fun _ hx => ite_eq_left hx
  have hw : EqOn G (zeroOff D u) D.boundary := fun _ hx => glued_wall D g _ hx
  refine ⟨G,hr.smooth_on hd ?_ hi,hi,hw⟩
  obtain ⟨r,C,ht,hC,hl⟩ := wall_estimate D hd he (zeroOff_cont D u)
    (α := 3/4) (β := 1/2) (by norm_num) (by norm_num) (by norm_num)
    (hu.holder (by norm_num) (by norm_num)) (hu.holder (by norm_num) (by norm_num))
  refine continuous_of_modulus D (by norm_num : (0:ℝ) < 1/2) ?_
    ⟨r,C,ht,hC,fun x hx y hy ht => ?_⟩
  · intro x hx
    exact (hr.reg hx).continuousAt.congr_of_eventuallyEq
      (eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => hi hy)
  · rw [hw hy]
    exact hl x hx y hy ht

theorem smooth_companion (s : Collar D) (hd : 2 ≤ d) (ha : a ∈ D.inner) :
    ∃ G H : V → Ops d, SmoothTest D G ∧
      (∀ x ∈ D.inner, leftD (axes d) (coords d ∘ axes d) G x = 0) ∧
      SmoothTest D H ∧ (∀ y ∈ D.boundary, H y = 0) ∧
      ∀ y ∈ D.boundary, ∀ᶠ z in 𝓝 y,
        H z = baseField d a z + G z - normalMatrix D z * closedKernel D ha z := by
  have ha' : a ∉ D.boundary := (show D.ρ a < 0 from ha).ne
  obtain ⟨J,hj,he⟩ := wall_test_field D ha'
  let B : Ambient d := ⟨fun y => -((sphereArea d)⁻¹ • J y),
    ((contDiff_const (c := (sphereArea d)⁻¹)).smul hj).neg⟩
  let N := normalAmbient s.factor
  let u := N.wall D * restrictWall D (trace_continuous D hd ha) + B.wall D
  have hu : Approximable s.factor u :=
    ((N.approx s.factor).mul (smooth_approximation s.factor hd ha)).add (B.approx s.factor)
  have hwall (y) (hy : y ∈ D.boundary) :
      zeroOff D u y = N.val y * closedKernel D ha y + B.val y := by
    rw [zeroOff_on _ hy,closed_wall D ha hy]
    rfl
  obtain ⟨g,hg⟩ := regular_class D hd ha
  have hnormal {y} (hy : |D.ρ y| ≤ s.radius) : N.val y = normalMatrix D y :=
    congrArg (coords d) (s.normal hy)
  have hv : zeroOff D u =ᶠ[ae D.surfaceMeasure] g.val := by
    filter_upwards [hg,D.ae_mem_boundary] with y hh hy
    rw [hwall y hy,← hh,hnormal (by rw [show D.ρ y = 0 from hy,abs_zero];exact s.pos.le)]
    change _ + -((sphereArea d)⁻¹ • J y) = _
    rw [(he y hy).self_of_nhds]
    rfl
  obtain ⟨G,hG,hGi,hGw⟩ := harmonic_closure s hd u hu g hv
  let H := fun z => -B.val z + G z - N.val z * closedKernel D ha z
  have hH : SmoothTest D H := ((B.reg.neg.contDiffOn).add hG).sub
    (N.reg.contDiffOn.mul (kernel_smooth_on D hd ha))
  refine ⟨G,H,hG,?_,hH,?_,?_⟩
  · intro x hx
    have hh : G =ᶠ[𝓝 x] hardyField D (coords d) g :=
      eventually_of_mem (D.isOpen_inner.mem_nhds hx) fun _ hy => hGi hy
    unfold leftD pd
    rw [hh.fderiv_eq]
    exact hardy_monogenic D (by omega) (axes_frame d) g x hx
  · intro y hy
    unfold H
    rw [hGw hy,hwall y hy]
    abel
  · intro y hy
    have hlt : |D.ρ y| < s.radius := by rw [show D.ρ y = 0 from hy,abs_zero];exact s.pos
    filter_upwards [he y hy,D.continuous.abs.continuousAt.eventually (gt_mem_nhds hlt)] with z hz ht
    unfold H
    rw [hnormal (le_of_lt ht)]
    simp only [B,hz,neg_neg,baseField]

end KS
end Szego.Geometry
