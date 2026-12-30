import SzegoDomain.ComplexPlanePair

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace ComplexConjugate
namespace Szego.Geometry.Para.Plane
open Szego.Model KS
local notation "E" => Space 2
variable {Ω : SmoothDomain 2} {p : Space 2}

variable {a x : Space 2} {hp : p ∈ Ω.inner}

def regularPart (hp : p ∈ Ω.inner) : E → Cl 1 :=
  Classical.choose (regular_remainder (n := 1) (by decide) hp)

lemma regular_smooth (hp : p ∈ Ω.inner) :
    ContDiffOn ℝ ∞ (regularPart hp) (closure Ω.inner) :=
  (Classical.choose_spec (regular_remainder (n := 1) (by decide) hp)).1

lemma regular_inner (hp : p ∈ Ω.inner) :
    EqOn (regularPart hp) (decode 1 ∘ rightField Ω 0 (regularRightTrace Ω 0 hp)) Ω.inner :=
  (Classical.choose_spec (regular_remainder (n := 1) (by decide) hp)).2.1

lemma regular_wall (hp : p ∈ Ω.inner) :
    regularPart hp =ᶠ[ae Ω.surfaceMeasure] decode 1 ∘ regularRightTrace Ω 0 hp :=
  (Classical.choose_spec (regular_remainder (n := 1) (by decide) hp)).2.2

def domain (Ω : SmoothDomain 2) : Set ℂ := point ⁻¹' Ω.inner

lemma domain_open (Ω : SmoothDomain 2) : IsOpen (domain Ω) :=
  Ω.isOpen_inner.preimage point.continuous

def S (hp : p ∈ Ω.inner) := value (closed Ω hp)
def R (hp : p ∈ Ω.inner) := value (regularPart hp)
def L (hp : p ∈ Ω.inner) (z : ℂ) := number (poleData 1 p (point z)) - R hp z
def residue : ℂ := ↑((2 * Real.pi)⁻¹)
def den (hp : p ∈ Ω.inner) (z : ℂ) := residue - (z - point.symm p) * R hp z

lemma residue_ne : residue ≠ 0 := by
  unfold residue
  exact Complex.ofReal_ne_zero.mpr (inv_ne_zero (by positivity))

lemma value_apply (f : E → Cl 1) (z : ℂ) : value f z = number (f (point z)) := rfl

lemma szego_inner (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    S hp z = value (kernel Ω hp) z := by
  rw [S,value_apply,value_apply,closed_eq Ω hp (show point z ∈ Ω.inner from hz)]

lemma garabedian_inner (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    L hp z = value (rightKernel Ω hp) z := by
  rw [L,R,value_apply,regular_inner hp hz,value_apply,rightKernel,Function.comp_apply,Function.comp_apply,
    garabedian,map_sub,map_sub]
  rfl

lemma szego_hol (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (S hp) z := by
  obtain ⟨h1,h2⟩ := (nt_kernel (n := 1) (by decide) hp (r := 2)
    (by norm_num)).2.2.1.1 _ hz
  exact ((differentiable_value_iff .left (z := z) (f := kernel Ω hp)
    (h1.differentiableAt one_ne_zero)).mpr h2).congr_of_eventuallyEq
      (eventually_of_mem ((domain_open Ω).mem_nhds hz) fun _ hy => szego_inner hp hy)

lemma regular_hol (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (R hp) z := by
  let G := decode 1 ∘ rightField Ω 0 (regularRightTrace Ω 0 hp)
  obtain ⟨h1,h2⟩ := (regular_projection (n := 1) (by decide) hp (r := 2)
    (by norm_num)).2.2.1.1 _ hz
  apply ((differentiable_value_iff .right (z := z) (f := G)
    (h1.differentiableAt one_ne_zero)).mpr h2).congr_of_eventuallyEq
  filter_upwards [(domain_open Ω).mem_nhds hz] with w hw
  exact congrArg number (regular_inner hp hw)

lemma den_hol (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ∈ domain Ω) :
    DifferentiableAt ℂ (den hp) z :=
  (differentiableAt_const residue).sub ((differentiableAt_id.sub_const _).mul (regular_hol hp hz))

lemma den_at (hp : p ∈ Ω.inner) : den hp (point.symm p) = residue := by simp [den]

lemma den_eq (hp : p ∈ Ω.inner) {z : ℂ} (hz : z ≠ point.symm p) :
    den hp z = (z - point.symm p) * L hp z := by
  rw [den,L,pole_number,LinearIsometryEquiv.symm_apply_apply,mul_sub,mul_left_comm,
    mul_inv_cancel₀ (sub_ne_zero.mpr hz),mul_one]
  rfl

theorem garabedian_residue (hp : p ∈ Ω.inner) :
    Tendsto (fun z => (z-point.symm p)*L hp z) (𝓝[≠] (point.symm p)) (𝓝 residue) := by
  have hx : point.symm p ∈ domain Ω := by
    rw [domain,mem_preimage,LinearIsometryEquiv.apply_symm_apply]
    exact hp
  rw [← den_at hp]
  refine ((den_hol hp hx).continuousAt.tendsto.mono_left nhdsWithin_le_nhds).congr' ?_
  exact eventually_of_mem self_mem_nhdsWithin fun _ hy => den_eq hp hy


end Szego.Geometry.Para.Plane
