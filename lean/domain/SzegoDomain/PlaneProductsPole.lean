import SzegoDomain.PlaneProducts

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Plane.Products
open KS NT Covariance Szego.Model
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {Ω : SmoothDomain 2} {x : Space 2}
variable {f g : Space 2 → Cl 1} {side : Side}

variable {a : Space 2} {ha : a ∈ Ω.inner}
variable {A B : Space 2 → Cl 1}


def regularPart (ha : a ∈ Ω.inner) := decode 1 ∘ rightField Ω 0 (regularRightTrace Ω 0 ha)
def residue : Cl 1 := (sphereArea 2)⁻¹ • (1 : Cl 1)
def poleTimes (ha : a ∈ Ω.inner) (y : V) :=
  residue - coordinate a y * regularPart ha y

lemma regular_holomorphic (ha : a ∈ Ω.inner) : Holomorphic Ω (regularPart ha) := by
  have hh := (regular_projection (by decide : 2 ≤ 1+1) ha (by norm_num : (1:ℝ)<2)).2.2.1.1
  exact fun y hy => ⟨(hh _ hy).1,left_iff_right.mpr (hh _ hy).2⟩

lemma kernel_holomorphic (ha : a ∈ Ω.inner) : Holomorphic Ω (kernel Ω ha) :=
  (nt_kernel (by decide : 2 ≤ 1+1) ha (by norm_num : (1:ℝ)<2)).2.2.1.1

lemma pole_holomorphic (ha : a ∈ Ω.inner) : Holomorphic Ω (poleTimes ha) :=
  (holomorphic_constant _).sub ((coordinate_mono a).mul (regular_holomorphic ha))

lemma scaled_pole (hx : x ≠ a) :
    coordinate a x * decode 1 (fundamental 2 0 a x) = residue := by
  have he : fundamental 2 0 a x = (sphereArea 2)⁻¹ • encode 1 (invFactor (x-a)) := by
    have hh : encode 1 (invFactor (x-a)) = cauchy (coords 2) 2 0 (x-a) * gamma 0 :=
      invFactor_lift .left _
    rw [hh,fundamental,cauchy,cauchy,sub_zero]
  have hn := norm_ne_zero_iff.mpr (sub_ne_zero.mpr hx)
  rw [he,map_smul,decode_encode,mul_smul_comm,coordinate,invFactor,mul_smul_comm,
    para_norm,inv_smul_smul₀ (pow_ne_zero 2 hn)]
  rfl

lemma pole_times_off (ha : a ∈ Ω.inner) (hx : x ≠ a) :
    poleTimes ha x = coordinate a x * rightKernel Ω ha x := by
  simp only [poleTimes,rightKernel,Function.comp_apply,garabedian,map_sub,mul_sub,
    scaled_pole hx,regularPart]

lemma pole_times_at (ha : a ∈ Ω.inner) : poleTimes ha a = residue := by
  rw [poleTimes,coordinate,sub_self,map_zero,zero_mul,sub_zero]

lemma regular_limit (ha : a ∈ Ω.inner) :
    ∀ᵐ y ∂Ω.surfaceMeasure, ∀ r : ℝ, 1 < r →
      Tendsto (regularPart ha) (coneFilter Ω y r) (𝓝 (decode 1 (regularRightTrace Ω 0 ha y))) := by
  obtain ⟨R,hR,hi,he⟩ := regular_remainder (by decide : 2 ≤ 1+1) ha
  filter_upwards [Ω.ae_mem_boundary,he] with y hy hv
  intro r _
  have h1 : Tendsto R (coneFilter Ω y r) (𝓝 (R y)) :=
    (hR.continuousOn y (wall_closure Ω hy)).tendsto.mono_left
      ((cone_inside Ω y r).trans (nhdsWithin_mono _ subset_closure))
  rw [hv,Function.comp_apply] at h1
  exact h1.congr' (eventually_of_mem ((cone_inside Ω y r) self_mem_nhdsWithin) fun _ h => hi h)

lemma pole_limit (ha : a ∈ Ω.inner) :
    ∀ᵐ y ∂Ω.surfaceMeasure, ∀ r : ℝ, 1 < r →
      Tendsto (poleTimes ha) (coneFilter Ω y r) (𝓝 (coordinate a y * rightBoundary Ω ha y)) := by
  have hc : rightBoundaryKernel Ω 0 ha = fundamentalLp Ω 0 ha - regularRightTrace Ω 0 ha :=
    boundary_split Ω (by decide) 0 (datumLp Ω ha)
  filter_upwards [Ω.ae_mem_boundary,regular_limit ha,fundamental_ae Ω 0 ha,
    Lp.coeFn_sub (fundamentalLp Ω 0 ha) (regularRightTrace Ω 0 ha)] with y hy hr hf hs
  intro r h
  have hn : y ≠ a := fun e => (show Ω.ρ a < 0 from ha).ne (e ▸ hy)
  have ht := ((coordinate_reg a).continuous.tendsto y).mono_left
    ((cone_inside Ω y r).trans nhdsWithin_le_nhds)
  rw [rightBoundary,Function.comp_apply,hc,hs,Pi.sub_apply,hf,map_sub,mul_sub,scaled_pole hn]
  exact tendsto_const_nhds.sub (ht.mul (hr _ h))

lemma kernel_limit (ha : a ∈ Ω.inner) :
    ∀ᵐ y ∂Ω.surfaceMeasure, ∀ r : ℝ, 1 < r →
      Tendsto (kernel Ω ha) (coneFilter Ω y r) (𝓝 (leftBoundary Ω ha y)) := by
  filter_upwards [nontangential_trace Ω (by decide) ha] with y hy
  exact fun r hr => ((decode 1).continuous.tendsto _).comp (hy r hr)


end Szego.Geometry.Para.Plane.Products
