import SzegoDomain.LeftSquare

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Low
open KS

variable {D : SmoothDomain d}

variable {P : SmoothDomain d} {t : ℝ} {x : Space d}
variable {F g B : Space d → Ops d} {m : ℕ}
variable {a : Space d} {Q : ℕ → SmoothDomain d}

variable {ha : a ∈ D.inner} {q : Ops d}

lemma Block.local_square (h : Block D ha q) (hd : 2 < d) (hc : IsPreconnected D.inner)
    {x : V} (hx : x ∈ D.inner) (he : ∀ᶠ y in 𝓝 x, ProductEquation D ha q y) :
    ∃ R : ℝ, 0 < R ∧ D.inner = ball a R := by
  let F := szegoKernel D ha
  let H := fun y => F y * (F y * q)
  have hf := szego_analytic D ha
  have hn : AnalyticOnNhd ℝ H D.inner :=
    fun y hy => (hf y hy).fun_mul ((hf y hy).fun_mul analyticAt_const)
  have hs : AnalyticOnNhd ℝ (leftD (axes d) (coords d ∘ axes d) H) D.inner := by
    unfold leftD
    apply Finset.analyticOnNhd_fun_sum
    intro i _ y hy
    let L := ContinuousLinearMap.apply ℝ (Ops d) (axes d i)
    have ha : AnalyticAt ℝ (L ∘ fderiv ℝ H) y := (L.analyticAt _).comp (hn.fderiv y hy)
    exact analyticAt_const.fun_mul ha
  exact h.rigid hd hc
    (fun _ hy => hs.eqOn_of_preconnected_of_eventuallyEq
      (analyticOnNhd_const (v := (0:Ops d))) hc hx he hy)

end Low
namespace Para
open Low
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {Ω : SmoothDomain (n+1)} {z p : Space (n+1)}

def LocalEquation (side : Side) (D : SmoothDomain (n+1)) {z : W} (hz : z ∈ D.inner) :=
  ∃ p ∈ D.inner, ∀ᶠ y in 𝓝 p,
    IsUnit (kernel D hz y) ∧ equation side (Ring.inverse ∘ kernel D hz) y

lemma square_of_left {hz : z ∈ Ω.inner} (hn : n ≤ 3)
    (hx : p ∈ Ω.inner) (hu : IsUnit (kernel Ω hz p))
    (hl : equation .left (Ring.inverse ∘ kernel Ω hz) p) :
    ProductEquation Ω hz 1 p := by
  have : CompleteSpace (Cl n) := FiniteDimensional.completeSpace ℝ (Cl n)
  have hf : ContDiffAt ℝ 2 (kernel Ω hz) p :=
    (decode n).contDiff.contDiffAt.comp p (szego_analytic Ω hz p hx).contDiffAt
  have he : ∀ᶠ y in 𝓝 p, IsUnit (kernel Ω hz y) :=
    hf.continuousAt.eventually (Units.isOpen.mem_nhds hu)
  have h := hf.differentiableAt (by norm_num)
  have hp := low_product hn h ((inverse_c2 hz hx hu).differentiableAt (by norm_num))
    (he.mono fun y hy => Ring.inverse_mul_cancel _ hy) (kernel_monogenic hz hx) hl
  let f := fun y => kernel Ω hz y * kernel Ω hz y
  have hh : DifferentiableAt ℝ f p := h.mul h
  have ht := (equation_iff .left hh).mp hp
  have eq : (fun y => szegoKernel Ω hz y * (szegoKernel Ω hz y * 1)) =ᶠ[𝓝 p]
      toLeft .left n ∘ f := by
    filter_upwards [Ω.isOpen_inner.mem_nhds hx] with y hy
    simp only [Function.comp_apply,mul_one,toLeft,f,encode_mul,encode_kernel Ω hz hy]
  unfold ProductEquation leftD pd
  rw [eq.fderiv_eq]
  exact ht

theorem low_left (Ω : SmoothDomain (n+1)) (hn : 1 < n) (hn' : n ≤ 3)
    (hc : IsPreconnected Ω.inner) (hz : z ∈ Ω.inner) :
    LocalEquation .left Ω hz ↔ ∃ R : ℝ, 0 < R ∧ Ω.inner = ball z R := by
  constructor
  · rintro ⟨x,hx,h⟩
    have hb : Block Ω hz 1 := ⟨one_ne_zero,transpose_one _,one_mul _,fun _ _ =>
      by rw [one_mul,mul_one]⟩
    refine hb.local_square (by omega) hc hx ?_
    filter_upwards [Ω.isOpen_inner.mem_nhds hx,h] with y hy hh
    exact square_of_left hn' hy hh.1 hh.2
  · rintro ⟨R,hr,he⟩
    have hd : 2 ≤ n+1 := by omega
    exact ⟨z,hz,eventually_of_mem (Ω.isOpen_inner.mem_nhds hz) fun y hy =>
      ⟨(centre_interior Ω hd hz hr he).2.1 y hy,centre_equations .left hd hz hr he y hy⟩⟩

end Para
end Szego.Geometry
