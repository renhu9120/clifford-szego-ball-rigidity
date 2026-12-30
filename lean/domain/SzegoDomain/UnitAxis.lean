import SzegoDomain.ConstantConjugation

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
open KS
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

variable {D : SmoothDomain (n+1)} {a : Space (n+1)}

open Low NT

namespace RightLow
variable {u v w : Cl n}

variable {Z : Fin (n+1) → Cl n}

variable {F G : Space (n+1) → Cl n} {x : Space (n+1)} {U : Set (Space (n+1))}

variable {ha : a ∈ D.inner}

lemma pair_of_kernel (hu : U ⊆ D.inner) (ho : IsOpen U)
    (he : ∀ x ∈ U, IsUnit (kernel D ha x) ∧ equation .right (Ring.inverse ∘ kernel D ha) x) :
    LocalPair U (kernel D ha) (Ring.inverse ∘ kernel D ha) := by
  have h1 (y) (hy : y ∈ U) : ContDiffAt ℝ 2 (kernel D ha) y :=
    (decode n).contDiff.contDiffAt.comp y (szego_analytic D ha y (hu hy)).contDiffAt
  have h2 (y) (hy : y ∈ U) := inverse_c2 ha (hu hy) (he y hy).1
  exact ⟨ho,fun y hy => equation_harmonic .left (h1 _ hy)
      (eventually_of_mem (ho.mem_nhds hy) fun z hz => kernel_monogenic ha (hu hz)),
    fun y hy => equation_harmonic .right (h2 _ hy)
      (eventually_of_mem (ho.mem_nhds hy) fun z hz => (he z hz).2),
    fun y hy => Ring.mul_inverse_cancel _ (he y hy).1,fun y hy => Ring.inverse_mul_cancel _ (he y hy).1,
    fun y hy => kernel_monogenic ha (hu hy),fun y hy => (he y hy).2⟩

lemma intertwiner (hd : 2 ≤ n+1) (hc : IsPreconnected D.inner) (ha : a ∈ D.inner)
    (hx : x ∈ D.inner) (u v : Cl n)
    (he : ∀ᶠ y in 𝓝 x, u * kernel D ha y = kernel D ha y * v) : u = v := by
  let A := represent n u
  let B := represent n v
  let K := closedKernel D ha
  have h0 : EqOn (fun y => A * szegoKernel D ha y) (fun y => szegoKernel D ha y * B) D.inner := by
    refine AnalyticOnNhd.eqOn_of_preconnected_of_eventuallyEq
      (fun y hy => analyticAt_const.fun_mul (szego_analytic D ha y hy))
      (fun y hy => (szego_analytic D ha y hy).fun_mul analyticAt_const) hc hx ?_
    filter_upwards [D.isOpen_inner.mem_nhds hx,he] with y hy hh
    rw [← encode_kernel D ha hy,encode_apply]
    unfold A B
    rw [← map_mul,← map_mul,hh]
  have h1 : EqOn (fun y => A*K y) (fun y => K y*B) D.inner := by
    intro y hy
    dsimp only [K]
    rw [closed_inner D ha hy];exact h0 hy
  have hk := closed_continuous D hd ha
  have h2 := h1.of_subset_closure (continuousOn_const.mul hk) (hk.mul continuousOn_const)
    subset_closure (Subset.refl _)
  let w := (szegoTrace D ha).val
  obtain ⟨hi,hm⟩ := trace_mass D (by omega) ha
  have hh : (∫ y, A*w y ∂D.surfaceMeasure) = ∫ y, w y*B ∂D.surfaceMeasure := by
    apply integral_congr_ae
    filter_upwards [D.ae_mem_boundary,closed_ae D hd ha] with y hy hz
    unfold w
    rw [← hz];exact h2 (wall_closure D hy)
  unfold w at hh
  rw [int_mul hi,mul_int hi,hm,mul_one,one_mul] at hh
  exact represent_injective _ hh

lemma LocalPair.unit_axis (h : LocalPair U (kernel D ha) G) (hn : n ≤ 3) (hd : 2 ≤ n+1)
    (hc : IsPreconnected D.inner) (hu : U ⊆ D.inner) (ht : IsPreconnected U)
    (hv : ∀ y ∈ U, IsUnit (vertical (kernel D ha) G y)) (hx : x ∈ U) :
    ∀ i, Commute (kernel D ha x) (pd (axis i) (kernel D ha) x) := by
  let F := kernel D ha
  let c := vertical F G x
  let b := G x * c * F x
  have hh (y) (hy : y ∈ U) (i) : Commute (pd (axis i) F y * G y) c :=
    (h.conditions hy).comm_of_axis hn (hv _ hy) (h.fixed_axis hn ht hv hx hy) i
  have he (y) (hy : y ∈ U) : c * F y = F y * b := by
    have eq : b = G y*c*F y := conjugation_constant h.op ht
      (fun _ hz => h.f_diff hz) (fun _ hz => h.g_diff hz) h.fg h.gf c hh hx hy
    rw [eq,← mul_assoc,← mul_assoc]
    change _ = kernel D ha y * G y * _ * _
    rw [h.fg y hy,one_mul]
  have he' : c = b := intertwiner hd hc ha (hu hx) c b (eventually_of_mem (h.op.mem_nhds hx) he)
  have hm : Commute c (F x) := (he x hx).trans (congrArg (F x * ·) he'.symm)
  intro i
  rw [h.recover_pd hx]
  exact ((h.conditions hx).comm_of_axis hn (hv _ hx) hm i).symm.mul_right (Commute.refl _)

end RightLow
end Para
end Szego.Geometry
