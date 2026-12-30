import SzegoDomain.AffineLeft

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Para.Affine
open KS NT Covariance Szego.Model
variable {n : ℕ}
local notation "W" => EuclideanSpace ℝ (Fin (n+1))
variable {D : SmoothDomain (n+1)} {a x : Space (n+1)}
variable {A B F φ : Space (n+1) → Cl n} {side : Side}


/-- Reversion fixes paravectors and reverses multiplication order. -/
def rev (n : ℕ) := Half.turnCl .right n

lemma rev_mul (u v : Cl n) : rev n (u*v) = rev n v * rev n u := by
  rw [rev,Half.turn_right,Half.turn_right,Half.turn_right,bar_mul,grade_mul]

lemma rev_twice (u : Cl n) : rev n (rev n u) = u := by
  unfold rev
  rw [Half.turn_right,Half.turn_right,← grade_bar,grade_twice,RightLow.invol]

lemma rev_para (y : W) : rev n (paraElement y) = paraElement y := by
  rw [← regPara_eq,rev,Half.turn_right,← grade_para,grade_twice]

lemma rev_generator (j : Fin n) : rev n (generator j) = generator j := by
  rw [← gen_succ];exact rev_para _

lemma rev_comp (A : W → Cl n) : rev n ∘ (rev n ∘ A) = A := funext fun _ => rev_twice _

lemma rev_solve {f : W → Cl n} (h : solvesLaplace f x) : solvesLaplace (rev n ∘ f) x :=
  solves_map _ h

lemma rev_clifford (h : CliffordPair .right D F φ) :
    CliffordPair .left D (rev n ∘ F) (rev n ∘ φ) := by
  obtain ⟨he,r,hr,hb,ht⟩ := h
  refine ⟨?_,r,hr,hb.map _,ht.mono fun y hy => ((rev n).continuous.tendsto _).comp hy⟩
  intro y hy
  have hc := (rev n).contDiff.contDiffAt.comp y (he y hy).1
  refine ⟨hc,(equation_iff .left (hc.differentiableAt one_ne_zero)).mpr ?_⟩
  rw [show toLeft .left n ∘ (rev n ∘ F) = toLeft .right n ∘ F from
      funext fun _ => Half.turn_encode .right _]
  exact (equation_iff .right ((he y hy).1.differentiableAt one_ne_zero)).mp (he y hy).2

lemma rev_clifford_left (h : CliffordPair .left D F φ) :
    CliffordPair .right D (rev n ∘ F) (rev n ∘ φ) := by
  obtain ⟨he,r,hr,hb,ht⟩ := h
  refine ⟨?_,r,hr,hb.map _,ht.mono fun y hy => ((rev n).continuous.tendsto _).comp hy⟩
  intro y hy
  have hc := (rev n).contDiff.contDiffAt.comp y (he y hy).1
  refine ⟨hc,(equation_iff .right (hc.differentiableAt one_ne_zero)).mpr ?_⟩
  have hh : toLeft .right n ∘ (rev n ∘ F) = toLeft .left n ∘ F := by
    funext z
    change toLeft .right n (rev n (F z)) = encode n (F z)
    rw [← Half.turn_encode]
    exact congrArg (encode n) (rev_twice _)
  rw [hh]
  exact (equation_iff .left ((he y hy).1.differentiableAt one_ne_zero)).mp (he y hy).2

lemma HardyField.turn (h : HardyField .right D F) : HardyField .left D (rev n ∘ F) := by
  obtain ⟨_,hm,hp⟩ := h
  exact ⟨_,(rev n).comp_memLp' hm,rev_clifford hp⟩

lemma HardyField.turnLeft (h : HardyField .left D F) : HardyField .right D (rev n ∘ F) := by
  obtain ⟨_,hm,hp⟩ := h
  exact ⟨_,(rev n).comp_memLp' hm,rev_clifford_left hp⟩

theorem products_turn : RightProducts D B ↔ LeftProducts D (rev n ∘ B) := by
  constructor
  · intro h F hf x hx
    have he := rev_solve (h _ hf.turnLeft x hx)
    simpa only [Function.comp_def,rev_mul,rev_twice] using he
  · intro h F hf x hx
    have he := rev_solve (h _ hf.turn x hx)
    simpa only [Function.comp_def,rev_mul,rev_twice] using he

theorem systems_turn : RightSystem D B ↔ LeftSystem D (rev n ∘ B) := by
  constructor
  · intro h x hx
    obtain ⟨hh,he⟩ := h x hx
    have hd := hh.1.differentiableAt (by norm_num)
    refine ⟨rev_solve hh,fun j => ?_⟩
    rw [pd_map _ hd,pd_map _ hd,he,rev_mul,rev_generator]
  · intro h x hx
    obtain ⟨hh,he⟩ := h x hx
    have hd := hh.1.differentiableAt (by norm_num)
    have hu := rev_solve hh
    rw [rev_comp] at hu
    refine ⟨hu,fun j => ?_⟩
    have he' := congrArg (rev n) (he j)
    rw [rev_mul,rev_generator,← pd_map _ hd,← pd_map _ hd,rev_comp] at he'
    exact he'

theorem forms_turn : RightForm D B ↔ LeftForm D (rev n ∘ B) := by
  constructor
  · rintro ⟨p,q,h⟩
    refine ⟨rev n p,rev n q,fun y hy => ?_⟩
    rw [Function.comp_apply,h y hy,map_add,rev_mul,rev_para]
  · rintro ⟨b,c,h⟩
    refine ⟨rev n b,rev n c,fun y hy => ?_⟩
    have he := congrArg (rev n) (h y hy)
    rw [Function.comp_apply,rev_twice,map_add,rev_mul,rev_para] at he
    exact he

theorem right_criterion (hn : 0 < n) : RightProducts D B ↔ RightSystem D B :=
  products_turn.trans ((left_criterion hn).trans systems_turn.symm)

theorem right_affine_iff (hn : 1 < n) (hc : IsPreconnected D.inner) :
    RightProducts D B ↔ RightForm D B :=
  products_turn.trans ((left_affine_iff hn hc).trans forms_turn.symm)


end Szego.Geometry.Para.Affine
