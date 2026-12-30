import SzegoDomain.LogLoss

noncomputable section
open ClassicalAnalysis Filter Metric MeasureTheory Set InnerProductSpace Topology
open scoped ContDiff RealInnerProductSpace
namespace Szego.Geometry.Counting
open KS NT Szego.Model Para.Plane
local notation "V" => EuclideanSpace ℝ (Fin 2)
variable {D : SmoothDomain 2} {x y a p : Space 2} {r : ℝ} {S : Set (Space 2)}

variable {f g : Space 2 → ℝ}

variable {k : Space 2 → ℝ} {t : ℝ}

def twice (j : ℕ) := 2*j+1

lemma twice_top : Tendsto twice atTop atTop :=
  tendsto_atTop_mono (fun j => show j ≤ twice j by unfold twice;omega) tendsto_id

lemma height_twice (j : ℕ) : height (twice j) = 2*height j := by
  unfold height twice;push_cast;ring

lemma tiny_twice (j : ℕ) : tiny (twice j) = (tiny j)^2 := by
  rw [tiny,height_twice,tiny,sq,← Real.exp_add]
  congr 1;ring

def weighted (D : SmoothDomain 2) (f g : V → ℝ) (j : ℕ) :=
  ∫ x in D.inner, (-normalized j g x) * Δ D (logPlus (tiny (twice j)) f) x

def dual (D : SmoothDomain 2) (f g : V → ℝ) (j : ℕ) :=
  ∫ x in D.inner, (-logPlus (tiny (twice j)) f x) * Δ D (logPlus (tiny j) g) x

lemma weighted_int {l : V → ℝ} (h : BoundaryData D f k) (h' : BoundaryData D g l) (j : ℕ) :
    IntegrableOn (fun x => (-normalized j g x) * Δ D (logPlus (tiny (twice j)) f) x)
      D.inner volume :=
  inner_integrable_cont D (((h'.reg (tiny_pos j)).continuousOn.div_const _).neg.mul
    (lap_cont (h.reg (tiny_pos _))))

theorem swap_limit {l : V → ℝ} (h : BoundaryData D f k) (h' : BoundaryData D g l) :
    Tendsto (fun j => weighted D f g j - dual D f g j / height j) atTop (𝓝 0) := by
  have he := (h.cross_limit h' (s := fun i => tiny (i/2)) (fun _ => tiny_pos _)).comp twice_top
  have hh : ∀ i, twice i / 2 = i := by intro i;unfold twice;omega
  simp only [Function.comp_def,hh] at he
  have ht := (he.const_mul 2).sub (h'.cross_limit h (s := fun i => tiny (twice i))
    (fun _ => tiny_pos _))
  rw [mul_zero,sub_zero] at ht
  refine ht.congr' (Eventually.of_forall fun j => ?_)
  have hw := green (h.reg (tiny_pos (twice j))) (h'.reg (tiny_pos j))
  unfold weighted dual
  simp only [normalized,neg_mul,div_mul_eq_mul_div,integral_neg,integral_div,height_twice]
  have hs (a : ℝ) : 2*(a/(2*height j)) = a/height j := by
    have := height_pos j
    field_simp
  rw [hs,← sub_div,← hw,sub_div]
  ring

def AtLeast (D : SmoothDomain 2) (f : V → ℝ) (p : V) (m : ℕ) :=
  p ∈ closure D.inner ∧ (m = 1 ∨ m = 2) ∧ ∃ A : ℝ, 0 < A ∧
    ∀ x ∈ closure D.inner, f x ≤ A * (radial p x)^m

lemma AtLeast.log_bound {m : ℕ} (h : AtLeast D f p m) (hn : ∀ x ∈ closure D.inner, 0 ≤ f x) :
    ∃ C : ℝ, ∀ j x, x ∈ closure D.inner →
      logPlus (tiny (twice j)) f x ≤ C - m*height j +
        m * Real.log (1 + radial p x/tiny j) := by
  obtain ⟨hp,hm,A,hA,hb⟩ := h
  refine ⟨Real.log (1+A),fun j x hx => ?_⟩
  have ht := tiny_pos j
  have hv : 0 ≤ radial p x := sq_nonneg _
  have hz := hn x hx
  have hu : tiny (twice j) + f x ≤ (1+A)*(tiny j + radial p x)^m := by
    rw [tiny_twice,add_mul,one_mul]
    refine add_le_add ?_ ((hb x hx).trans
      (mul_le_mul_of_nonneg_left (pow_le_pow_left₀ hv (le_add_of_nonneg_left ht.le) _) hA.le))
    rcases hm with rfl|rfl
    · rw [pow_one];nlinarith [tiny_le j]
    · gcongr;exact le_add_of_nonneg_right hv
  refine (Real.log_le_log (add_pos_of_pos_of_nonneg (tiny_pos _) hz) hu).trans_eq ?_
  rw [Real.log_mul (by positivity) (by positivity),Real.log_pow,
    show tiny j+radial p x = tiny j*(1+radial p x/tiny j) by field_simp,
    Real.log_mul ht.ne' (by positivity),log_tiny]
  ring


end Szego.Geometry.Counting
