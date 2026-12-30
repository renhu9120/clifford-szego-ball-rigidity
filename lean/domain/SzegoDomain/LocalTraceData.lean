import SzegoDomain.LocalTraceRetraction

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry
open Szego.Model KS
variable {d : ℕ}
local notation "V" => EuclideanSpace ℝ (Fin d)
variable {D : SmoothDomain d} {p : Space d}

namespace Para
open NT
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {Ω : SmoothDomain (n+1)} {a : Space (n+1)} {f g : Space (n+1) → Cl n}

abbrev LocalData (Ω : SmoothDomain (n+1)) := {φ : SquareData Ω // LocalTrace Ω φ.val}

theorem local_representative (h : LocalTrace Ω f) :
    ∃ φ : Data n, EqOn φ.val f Ω.boundary ∧ φ.val =ᶠ[ae Ω.surfaceMeasure] f := by
  obtain ⟨F,hF,he⟩ := h.extend
  exact ⟨⟨F,hF⟩,he,LocalTrace.ae he⟩

lemma local_memLp (h : LocalTrace Ω f) : MemLp f 2 Ω.surfaceMeasure :=
  wall_l2 Ω (LocalTrace.iff_contDiffOn.mp h).continuousOn

def localData (h : LocalTrace Ω f) : LocalData Ω := ⟨⟨f,local_memLp h⟩,h⟩

lemma data_consistency (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner)
    {v : SquareData Ω} {φ : Data n} (he : φ.val =ᶠ[ae Ω.surfaceMeasure] v.val) :
    leftInput Ω ha φ = leftSquare hd ha v ∧
    rightInput Ω ha φ = rightSquare hd ha v ∧
    firstTerm Ω ha φ = firstSquareTerm hd ha v ∧
    secondTerm Ω ha φ = secondSquareTerm hd ha v := by
  have hu : squareWeight hd ha v = weightLp Ω ha φ := by
    apply Lp.ext
    filter_upwards [squareWeight_ae hd ha v,weighted_ae Ω (szegoTrace Ω ha).val (asData φ),
      he] with y hy hz hh
    rw [hy,weightLp,hz,← hh]
    rfl
  unfold leftSquare rightSquare firstSquareTerm secondSquareTerm
  rw [hu]
  exact ⟨rfl,rfl,rfl,rfl⟩

theorem local_tests (hd : 2 ≤ n+1) (ha : a ∈ Ω.inner)
    (P : (W → Cl n) → (W → Cl n) → (W → Cl n) → (W → Cl n) → Prop) :
    (∀ φ : Data n, P (leftInput Ω ha φ) (rightInput Ω ha φ)
      (firstTerm Ω ha φ) (secondTerm Ω ha φ)) ↔
    (∀ v : LocalData Ω, P (leftSquare hd ha v.val) (rightSquare hd ha v.val)
      (firstSquareTerm hd ha v.val) (secondSquareTerm hd ha v.val)) := by
  constructor
  · intro H v
    obtain ⟨φ,_,he⟩ := local_representative v.property
    obtain ⟨hl,hr,ht,hw⟩ := data_consistency hd ha he
    rw [← hl,← hr,← ht,← hw]
    exact H φ
  · intro H φ
    have hf : LocalTrace Ω φ.val := LocalTrace.restrict φ.property (fun _ _ => rfl)
    let v : LocalData Ω := ⟨includeSmooth Ω φ,hf⟩
    have he : φ.val =ᶠ[ae Ω.surfaceMeasure] v.val.val := EventuallyEq.rfl
    obtain ⟨hl,hr,ht,hw⟩ := data_consistency hd ha he
    rw [hl,hr,ht,hw]
    exact H v

lemma projection_congr {s : Side} {r : ℝ} {u F : W → Cl n}
    (hf : HardyProjection s Ω r f u F) (he : f =ᶠ[ae Ω.surfaceMeasure] g) :
    HardyProjection s Ω r g u F := by
  refine ⟨hf.1.ae_eq he,hf.2.1,hf.2.2.1,fun v W₀ hv hV => ?_⟩
  refine Eq.trans (integral_congr_ae ?_) (hf.2.2.2 v W₀ hv hV)
  filter_upwards [he] with y hy
  rw [hy]

theorem local_projection (s : Side) (hd : 2 ≤ n+1) (hf : LocalTrace Ω f)
    {r : ℝ} (hr : 1 < r) :
    ∃ G : W → Cl n, ContDiffOn ℝ ∞ G (closure Ω.inner) ∧
      HardyProjection s Ω r f G G ∧ LocalTrace Ω G ∧
      ∃ ψ : Data n, EqOn ψ.val G Ω.boundary ∧
        ψ.val =ᶠ[ae Ω.surfaceMeasure] Switch.projection s (local_memLp hf) := by
  obtain ⟨φ,_,he⟩ := local_representative hf
  obtain ⟨G,hG,hi,ha⟩ := projection_preserves s hd Ω φ.property
    ((he.fun_comp (encode n)).trans (Switch.data_ae (local_memLp hf)))
  have hlocal := LocalTrace.iff_contDiffOn.mpr (hG.mono (wall_closure Ω))
  obtain ⟨ψ,hψ,hψ'⟩ := local_representative hlocal
  refine ⟨G,hG,?_,hlocal,ψ,hψ,hψ'.trans ha⟩
  have hp := projection_realized s hd hr (Switch.data_ae (local_memLp hf))
  obtain ⟨h₁,h₂,⟨hm,hb,hl⟩,ho⟩ := hp
  refine ⟨h₁,h₂.ae_eq ha.symm,⟨?_,maximal_iff.mpr ?_,?_⟩,?_⟩
  · intro x hx
    have h : G =ᶠ[𝓝 x] recoverField s Ω (sideProjection s Ω (Switch.data (local_memLp hf))) :=
      eventually_of_mem (Ω.isOpen_inner.mem_nhds hx) fun _ hy => hi hy
    have eq := (hm x hx).2
    refine ⟨(hm x hx).1.congr_of_eventuallyEq h,?_⟩
    cases s <;> unfold equation at eq ⊢ <;> first
      | unfold leftD pd at eq ⊢;rw [h.fderiv_eq];exact eq
      | unfold rightD pd at eq ⊢;rw [h.fderiv_eq];exact eq
  · obtain ⟨g,hg,h⟩ := maximal_iff.mp hb
    exact ⟨_,hg,h.mono fun p hp x hx => by rw [hi hx.1];exact hp _ hx⟩
  · filter_upwards [ha,hl] with p hp ht
    rw [hp]
    exact ht.congr' (eventually_of_mem ((cone_inside Ω p r) self_mem_nhdsWithin)
      fun _ hy => (hi hy).symm)
  · intro v G hv hV
    refine (integral_congr_ae ?_).trans (ho v G hv hV)
    filter_upwards [ha] with y hy
    rw [hy]


end Para
end Szego.Geometry
