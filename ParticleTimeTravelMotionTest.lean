module

public import ParticleTimeTravelMotionScore
import all KernelComparison

/-! # A bounded test for every possible starting parent

Take the minimum of the tests over the candidate starting sites.
Each individual test satisfies the same one-attempt bound, hence the
minimum does too. Iteration costs a constant depending only on the model.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {ι : Type*} [Fintype ι] [Nonempty ι]

def timeMotionTest (A : Set (Point d)) (q : ℝ) (r : ι → Point d) (x : Point d) : ℝ :=
  Finset.univ.inf' Finset.univ_nonempty (fun i => timeMotionScore M A q (r i) x)

theorem measurable_timeMotionTest {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Set (Point d)} {r : Ω → ι → Point d} {x : Ω → Point d} (q : ℝ)
    (ha : MeasurableSet {ω | x ω ∈ A ω}) (hr : ∀ i, Measurable fun ω => r ω i)
    (hx : Measurable x) :
    Measurable (fun ω => timeMotionTest M (A ω) q (r ω) (x ω)) :=
  (Continuous.finset_inf'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun (i : ι) _ => continuous_apply (A := fun _ : ι => ℝ) i)).measurable.comp
      (Measurable.of_eval fun i => measurable_timeMotionScore M q ha (hr i) hx)

variable {A : Set (Point d)} {q R : ℝ} (r : ι → Point d)

theorem timeMotionTest_le (A : Set (Point d)) (q : ℝ) (x : Point d) (a : ι) :
    timeMotionTest M A q r x ≤ timeMotionScore M A q (r a) x :=
  Finset.inf'_le (fun i => timeMotionScore M A q (r i) x) (Finset.mem_univ a)

theorem timeMotionTest_mem (hq : 0 ≤ q) (x : Point d) :
    timeMotionTest M A q r x ∈ Icc (0:ℝ) 1 := by
  obtain ⟨i⟩ := ‹Nonempty ι›
  exact ⟨Finset.le_inf' _ _ (fun _ _ => (timeMotionScore_mem M hq _ _).1),
    (timeMotionTest_le M r A q x i).trans (timeMotionScore_mem M hq _ _).2⟩

theorem timeMotionTest_root (i : ι) (hr : r i ∉ A) (q : ℝ) :
    timeMotionTest M A q r (r i) ≤ 2*q :=
  (timeMotionTest_le M r A q (r i) i).trans (timeMotionScore_root M hr q)

theorem timeMotionTest_target {x : Point d} (hx : x ∈ A) (q : ℝ) :
    1 ≤ timeMotionTest M A q r x :=
  Finset.le_inf' _ _ fun _ _ => (timeMotionScore_target M hx q _).ge

private theorem motion_iterate {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ y, |f y| ≤ 1)
    (s : ℝ) (h : ∀ x, attemptTest M s f x ≤ timeMotionFactor M * f x)
    (k : ℕ) (x : Point d) :
    (attemptTest M s)^[k] f x ≤ timeMotionFactor M ^ k * f x := by
  have hp := zero_le_one.trans (timeMotionFactor_ge_one M)
  induction k generalizing x with
  | zero => simp
  | succ k ih =>
    rw [Function.iterate_succ_apply',pow_succ,mul_assoc]
    refine le_trans ?_ (mul_le_mul_of_nonneg_left (h x) (pow_nonneg hp k))
    rw [attemptTest_eq_integral,attemptTest_eq_integral,← integral_const_mul]
    refine integral_mono (integrable_attemptPayoff M s (measurable_iterate_attemptTest M s k hf)
      (abs_iterate_attemptTest_le M s k hb) x)
      ((integrable_attemptPayoff M s hf hb x).const_mul _) fun g => ?_
    have ha := massAcceptance_mem_Icc M s x (x+g)
    dsimp only [attemptPayoff]
    rw [mul_add (timeMotionFactor M ^ k),mul_left_comm (timeMotionFactor M ^ k),
      mul_left_comm (timeMotionFactor M ^ k)]
    exact add_le_add (mul_le_mul_of_nonneg_left (ih _) ha.1)
      (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr ha.2))

/-- A single bound for all deletion thresholds and all current sites. -/
theorem time_motion_test (hm : MeasurableSet A) (hR : exp (-R) ≤ q)
    (hn : ∀ i x, timeTravelAccept M x (A ∩ closedBall (r i) R) ≤
      (1 + M.p (r i) / M.p x) * q) (s : ℝ) (x : Point d) :
    replacementTest M s (timeMotionTest M A q r) x ≤
      timeMotionFactor M ^ M.T * timeMotionTest M A q r x := by
  let f := timeMotionTest M A q r
  have hq : 0 ≤ q := (exp_pos _).le.trans hR
  have hf : Measurable f := measurable_timeMotionTest M (A := fun _ => A)
    (r := fun _ => r) (x := id) q hm (fun _ => measurable_const) measurable_id
  have hb (y) : |f y| ≤ 1 :=
    (abs_of_nonneg (timeMotionTest_mem M (A := A) r hq y).1).trans_le (timeMotionTest_mem M r hq y).2
  refine motion_iterate M hf hb s (fun y => ?_) M.T x
  obtain ⟨i,_,hi⟩ := Finset.exists_mem_eq_inf' Finset.univ_nonempty
    (fun i => timeMotionScore M A q (r i) y)
  have he : f y = timeMotionScore M A q (r i) y := hi
  rw [he]
  have hg : Measurable (timeMotionScore M A q (r i)) := measurable_timeMotionScore M
    (A := fun _ => A) (r := fun _ => r i) (x := id) q hm measurable_const measurable_id
  have hbg (z) : |timeMotionScore M A q (r i) z| ≤ 1 :=
    (abs_of_nonneg (timeMotionScore_mem M (A := A) hq _ z).1).trans_le
      (timeMotionScore_mem M hq _ z).2
  exact (attemptTest_mono M s hf hg hb hbg (fun z => timeMotionTest_le M r A q z i) y).trans
    (time_motion_attempt M hm hR (r i) (hn i) s y)

end ParticleReview.Shrinking
