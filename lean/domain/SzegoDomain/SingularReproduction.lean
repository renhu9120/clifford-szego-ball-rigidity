import SzegoDomain.SmoothCompanion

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

theorem singular_reproduction (hd : 2 ≤ d) (hq : Exhaustion D a Q) (ha : a ∈ D.inner)
    {τ : ℕ → ℝ} (ht : Tendsto τ atTop (𝓝 0)) (hl : ∀ i, Level D (Q i) (τ i))
    (hg : RightTest D g) (hp : PolyBound D g m) :
    (∀ i, Integrable (fun y => g y * szegoKernel D ha y) (Q i).surfaceMeasure) ∧
    Tendsto (fun i => ∫ y, g y * szegoKernel D ha y ∂(Q i).surfaceMeasure) atTop (𝓝 (g a)) := by
  obtain ⟨s⟩ := has_collar D
  obtain ⟨G,H,hG,hmono,hH,hz,he⟩ := smooth_companion s hd ha
  have h0 := flux_vanish hH hz hg hp hq ht hl
  have hr (i) := hq.reproduces hd (fun _ hx => (hG.reg hx).of_le (by simp)) hmono i g
    (fun _ hx => (hg _ (hq.inside i hx)).1)
    (fun _ hx => (hg _ (hq.inside i (subset_closure hx))).2)
  have hi (i) : Integrable (fun y => g y * szegoKernel D ha y) (Q i).surfaceMeasure := by
    apply (Q i).integrable_of_continuousOn
    intro y hy
    have hin := hq.inside i (wall_closure _ hy)
    exact ((hg _ hin).1.continuousAt.mul
      (szego_interior D (by omega) ha hin).1.continuousAt).continuousWithinAt
  refine ⟨hi,?_⟩
  have h1 := (tendsto_const_nhds (x := g a)).sub h0
  rw [sub_zero] at h1
  apply h1.congr'
  filter_upwards [hq.neighborhood he] with i hh
  have hsub : fluxPair (Q i) g H =
      (∫ y, g y * surfaceWeight D a G y ∂(Q i).surfaceMeasure) -
      (∫ y, g y * szegoKernel D ha y ∂(Q i).surfaceMeasure) := by
    rw [← integral_sub (hr i).1 (hi i)]
    apply integral_congr_ae
    filter_upwards [(Q i).ae_mem_boundary] with y hy
    have hx := hq.inside i (wall_closure _ hy)
    have hsq : normalMatrix (Q i) y * normalMatrix (Q i) y = 1 := by
      rw [normalMatrix,cliff_sq (axes_frame d),(Q i).norm_normal_of_mem_boundary hy,one_pow,one_smul]
    have hm : normalMatrix (Q i) y = normalMatrix D y := by rw [normalMatrix,hq.normal];rfl
    rw [hh y hy,closed_inner D ha hx,surfaceWeight,← hm,mul_sub,← mul_assoc
      (normalMatrix (Q i) y) (normalMatrix (Q i) y),hsq,one_mul,mul_sub]
  rw [hsub,(hr i).2,sub_sub_cancel]

end KS
end Szego.Geometry
