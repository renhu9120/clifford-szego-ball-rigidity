import SzegoDomain.RadialMoments

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry

variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
open Szego.Model

namespace Para
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))

def rightLayer (D : SmoothDomain d) (B : V → Ops d) (z : V) :=
  ∫ y, B y * cauchy (coords d) d z y ∂D.surfaceMeasure

lemma bracket_expand (u v : V) (A : Ops d) :
    bracket v A u = A * coords d u * coords d v - coords d v * (coords d u * A) := by
  have h := cliff_anti (axes_frame d) v u
  have hs : coords d v * coords d u =
      (2 * ⟪v,u⟫) • (1 : Ops d) - coords d u * coords d v := eq_sub_of_add_eq h
  rw [bracket_apply,anti_apply,wedge_apply,sub_mul,mul_sub,smul_mul_assoc,one_mul,
    mul_smul_comm,mul_one,← mul_assoc (coords d v),hs,sub_mul,smul_mul_assoc,one_mul,
    mul_smul,two_smul,mul_assoc A]
  abel

lemma cauchy_bdd (D : SmoothDomain d) {z : V} (hz : z ∉ D.boundary) :
    MemLp (cauchy (coords d) d z) ⊤ D.surfaceMeasure := by
  have hc : ContinuousOn (cauchy (coords d) d z) D.boundary := by
    intro y hy
    have hn : y ≠ z := fun e => hz (e ▸ hy)
    exact (cauchy_smooth _ hn).continuousAt.continuousWithinAt
  obtain ⟨C,hC⟩ := D.isCompact_boundary.exists_bound_of_continuousOn hc
  exact MemLp.of_bound (SmoothDomain.aestronglyMeasurable_of_continuousOn hc) C
    (D.ae_mem_boundary.mono fun _ hy => hC _ hy)

variable {D : SmoothDomain d} {B : Space d → Ops d} {z : Space d}

theorem WeightMoments.relate (h : WeightMoments D B) (hd : 0 < d) (hz : z ∉ D.boundary)
    (v : V) :
    rightLayer D B z * coords d v = coords d v * layer D (coords d) B z := by
  let K := cauchy (coords d) d z
  have hk := cauchy_bdd D hz
  have hb := memLp_one_iff_integrable.mpr h.base.1
  have hi : Integrable (fun y => B y * K y) D.surfaceMeasure := hb.integrable_mul hk
  have hj : Integrable (fun y => K y * B y) D.surfaceMeasure := hk.integrable_mul hb
  have he (y) : (‖y-z‖^d)⁻¹ • bracket v (B y) (y-z) =
      B y * K y * coords d v - coords d v * (K y * B y) := by
    unfold K
    rw [bracket_expand,cauchy,mul_smul_comm,smul_mul_assoc,smul_mul_assoc,mul_smul_comm,smul_sub]
  have hz' := h.radial hd hz v
  simp_rw [he] at hz'
  rw [integral_sub (hi.mul_const _) (hj.const_mul _),mul_int hi,int_mul hj] at hz'
  exact sub_eq_zero.mp hz'

theorem WeightMoments.central (h : WeightMoments D B) (hd : 0 < d) (hz : z ∉ D.boundary)
    (i j : Fin d) :
    Commute (layer D (coords d) B z) (gamma i * gamma j) := by
  have e (k : Fin d) := h.relate hd hz (axes d k)
  simp only [coords_axis] at e
  let G := layer D (coords d) B z
  have he : G * gamma i = gamma i * rightLayer D B z := by
    have h' := congrArg (fun u => gamma i * u * gamma i) (e i)
    rw [← mul_assoc (gamma i) (gamma i),gamma_sq,one_mul,
      ← mul_assoc (gamma i) (rightLayer D B z),mul_assoc _ (gamma i) (gamma i),
      gamma_sq,mul_one] at h'
    exact h'.symm
  change G * (gamma i * gamma j) = gamma i * gamma j * G
  rw [← mul_assoc,he,mul_assoc,e j,mul_assoc]

theorem WeightMoments.outside_zero (h : WeightMoments D B) (hd : 0 < d)
    (hz : z ∉ closure D.inner) : layer D (coords d) B z = 0 := by
  have h1 : MonoTest D (fun _ => 1) :=
    ⟨fun _ _ => contDiffAt_const,fun _ _ => by simp [leftD,pd]⟩
  have hn (x) (hx : x ∈ closure D.inner) : x ≠ z := fun e => hz (e ▸ hx)
  have hK : MonoTest D (cauchy (coords d) d z) :=
    ⟨fun x hx => cauchy_C1 (hn x hx) _,
     fun x hx => cauchy_left (axes_frame d) hd (hn x (subset_closure hx))⟩
  have e := (h _ _ h1 (fun _ => (evenAlg d).one_mem) hK).2
  simp only [transpose_one,one_mul] at e
  have hr : rightLayer D B z = 0 := e
  let i : Fin d := ⟨0,hd⟩
  have hp := h.relate hd (show z ∉ D.boundary from fun hy => hz (wall_closure D hy)) (axes d i)
  rw [hr,zero_mul,coords_axis] at hp
  have he := congrArg (gamma i * ·) hp.symm
  rwa [← mul_assoc,gamma_sq,one_mul,mul_zero] at he

end Para
end Szego.Geometry
