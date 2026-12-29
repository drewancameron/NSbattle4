module

public import ParticleTimeTravelMotionRaw
public import ParticleTimeTravelMotionNear
import all KernelComparison

/-! # An exponential test for an accepted visit from a remote ancestor

The test equals one on the target. Elsewhere it combines the distance
to the root and a prior density ratio, capped at one. The cap keeps all
birth tests bounded even where the prior density is arbitrarily small.
-/

@[expose] public section
noncomputable section
open MeasureTheory Metric Real Set NestedSampling
open scoped Classical
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

def timeMotionWeight (q : ℝ) (r x : Point d) : ℝ :=
  q * exp ‖x-r‖ * (1 + M.p r / M.p x)

def timeMotionScore (A : Set (Point d)) (q : ℝ) (r x : Point d) : ℝ :=
  if x ∈ A then 1 else min 1 (timeMotionWeight M q r x)

def timeMotionFactor : ℝ := 2 + ∫ g, exp ‖g‖ ∂M.proposal

theorem timeMotionFactor_ge_one : 1 ≤ timeMotionFactor M := by
  unfold timeMotionFactor
  exact (by norm_num : (1:ℝ) ≤ 2).trans
    (le_add_of_nonneg_right (integral_nonneg fun _ => (exp_pos _).le))

theorem measurable_timeMotionScore {Ω : Type*} [MeasurableSpace Ω]
    {A : Ω → Set (Point d)} {r x : Ω → Point d} (q : ℝ)
    (ha : MeasurableSet {ω | x ω ∈ A ω}) (hr : Measurable r) (hx : Measurable x) :
    Measurable (fun ω => timeMotionScore M (A ω) q (r ω) (x ω)) := by
  have hp := M.p_smooth.continuous.measurable
  exact Measurable.ite ha measurable_const (measurable_const.min
    ((measurable_const.mul (hx.sub hr).norm.exp).mul
      (measurable_const.add ((hp.comp hr).div (hp.comp hx)))))

variable {q R : ℝ} {A : Set (Point d)}

theorem timeMotionScore_mem (hq : 0 ≤ q) (r x : Point d) :
    timeMotionScore M A q r x ∈ Icc (0:ℝ) 1 := by
  have hp := M.p_pos x
  have hr := M.p_pos r
  unfold timeMotionScore timeMotionWeight
  split
  · exact ⟨zero_le_one,le_rfl⟩
  · exact ⟨le_min zero_le_one (by positivity),min_le_left ..⟩

theorem timeMotionScore_root {r : Point d} (hr : r ∉ A) (q : ℝ) :
    timeMotionScore M A q r r ≤ 2*q := by
  rw [timeMotionScore,ite_eq_right hr]
  apply (min_le_right ..).trans_eq
  simp [timeMotionWeight,(M.p_pos r).ne',mul_comm,one_add_one_eq_two]

theorem timeMotionScore_target {x : Point d} (hx : x ∈ A) (q : ℝ) (r : Point d) :
    timeMotionScore M A q r x = 1 := ite_eq_left hx

private theorem motion_weight_step (hq : 0 ≤ q) (r x g : Point d) :
    massAcceptance M 1 x (x+g) * timeMotionWeight M q r (x+g) ≤ exp ‖g‖ * timeMotionWeight M q r x := by
  let a := massAcceptance M 1 x (x+g)
  have h := massAcceptance_mem_Icc M 1 x (x+g)
  have hx := M.p_pos x
  have hy := M.p_pos (x+g)
  have hr := M.p_pos r
  have hratio : a ≤ M.p (x+g) / M.p x := by
    simp only [a,massAcceptance,M.mass_lt_one,ite_true]
    exact min_le_right ..
  have ha : a * (1 + M.p r / M.p (x+g)) ≤ 1 + M.p r / M.p x := by
    rw [mul_add,mul_one]
    refine add_le_add h.2 ((mul_le_mul_of_nonneg_right hratio (by positivity)).trans_eq ?_)
    field_simp
  have he : exp ‖x+g-r‖ ≤ exp ‖g‖ * exp ‖x-r‖ := by
    rw [← exp_add,exp_le_exp]
    simpa only [add_sub_cancel_left] using norm_sub_le_norm_sub_add_norm_sub (x+g) x r
  have hh := mul_le_mul (mul_le_mul_of_nonneg_left he hq) ha
    (mul_nonneg h.1 (by positivity)) (by positivity)
  unfold timeMotionWeight
  change a * _ ≤ _
  linarith only [hh]

private theorem motion_weight_far (hR : exp (-R) ≤ q) (r y : Point d)
    (hy : y ∉ A ∩ closedBall r R) :
    timeMotionScore M A q r y ≤ timeMotionWeight M q r y := by
  rw [timeMotionScore]
  split
  next h =>
    have hd : R < ‖y-r‖ := lt_of_not_ge fun h' =>
      hy ⟨h,mem_closedBall.mpr (by rwa [dist_eq_norm])⟩
    have hq := (exp_pos _).le.trans hR
    have ht : 1 ≤ q * exp ‖y-r‖ := by
      refine le_trans ?_ (mul_le_mul_of_nonneg_right hR (exp_pos _).le)
      rw [← exp_add,one_le_exp_iff]
      linarith only [hd]
    exact ht.trans (le_mul_of_one_le_right (by positivity)
      (le_add_of_nonneg_right (div_nonneg (M.p_pos r).le (M.p_pos y).le)))
  exact min_le_right ..

/-- The loss in the test per constrained attempt is bounded uniformly
in the cut. The two hypotheses on q control the far and near regions. -/
theorem time_motion_attempt (hm : MeasurableSet A) (hR : exp (-R) ≤ q)
    (r : Point d) (hn : ∀ x, timeTravelAccept M x (A ∩ closedBall r R) ≤
      (1 + M.p r / M.p x) * q) (s : ℝ) (x : Point d) :
    attemptTest M s (timeMotionScore M A q r) x ≤
      timeMotionFactor M * timeMotionScore M A q r x := by
  let f := timeMotionScore M A q r
  let B := A ∩ closedBall r R
  have hq := (exp_pos _).le.trans hR
  have hf : Measurable f := measurable_timeMotionScore M (A := fun _ => A)
    (r := fun _ => r) (x := id) q hm measurable_const measurable_id
  have hu (y) : f y ∈ Icc (0:ℝ) 1 := timeMotionScore_mem M hq r y
  have hb (y) : |f y| ≤ 1 := by rw [abs_of_nonneg (hu y).1]; exact (hu y).2
  change attemptTest M s f x ≤ timeMotionFactor M * f x
  by_cases h : f x = 1
  · rw [h,mul_one]
    exact ((le_abs_self _).trans (abs_iterate_attemptTest_le M s 1 hb x)).trans
      (timeMotionFactor_ge_one M)
  have he : f x = timeMotionWeight M q r x := by
    unfold f timeMotionScore at h ⊢
    by_cases ha : x ∈ A
    · exact (h (ite_eq_left ha)).elim
    rw [ite_eq_right ha] at h ⊢
    exact min_eq_right (le_of_not_ge fun h' => h (min_eq_left h'))
  have hk : timeTravelAccept M x B ≤ f x := by
    rw [he,timeMotionWeight,mul_comm _ (1 + M.p r / M.p x)]
    exact (hn x).trans (mul_le_mul_of_nonneg_left
      (le_mul_of_one_le_right hq (one_le_exp (norm_nonneg _)))
      (add_nonneg zero_le_one (div_nonneg (M.p_pos _).le (M.p_pos _).le)))
  have hB : MeasurableSet B := hm.inter measurableSet_closedBall
  have hi := integrable_timeTravelAccept M x hB
  have hj := (time_motion_gaussian M).mul_const (f x)
  rw [attemptTest_eq_integral]
  calc
    _ ≤ ∫ g, (B.indicator (massAcceptance M 1 x) (x+g) + exp ‖g‖ * f x) + f x ∂M.proposal := by
      refine integral_mono (integrable_attemptPayoff M s hf hb x)
        ((hi.add hj).add (integrable_const _)) fun g => ?_
      let a := massAcceptance M s x (x+g)
      have hap : a ∈ Icc (0:ℝ) 1 := massAcceptance_mem_Icc ..
      have hal : a ≤ massAcceptance M 1 x (x+g) := by
        by_cases hs : M.mass (x+g) < s
        · simp [a,massAcceptance,hs,M.mass_lt_one]
        · simpa only [a,massAcceptance,ite_eq_right hs] using (massAcceptance_mem_Icc M 1 x (x+g)).1
      change a * f (x+g) + (1-a)*f x ≤ _
      refine add_le_add ?_ (mul_le_of_le_one_left (hu x).1 (sub_le_self _ hap.1))
      by_cases hg : x+g ∈ B
      · rw [indicator_of_mem hg]
        exact ((mul_le_of_le_one_right hap.1 (hu _).2).trans hal).trans
          (le_add_of_nonneg_right (mul_nonneg (exp_pos _).le (hu x).1))
      rw [indicator_of_notMem hg,zero_add,he]
      exact (mul_le_mul hal (motion_weight_far M hR r (x+g) hg) (hu _).1
        (massAcceptance_mem_Icc ..).1).trans (motion_weight_step M hq r x g)
    _ ≤ _ := by
      have hsum : Integrable (fun g => B.indicator (massAcceptance M 1 x) (x+g) +
          exp ‖g‖ * f x) M.proposal := hi.add hj
      rw [integral_add hsum (integrable_const _),integral_add hi hj,
        integral_mul_const,integral_const,probReal_univ,one_smul]
      refine (add_le_add (add_le_add hk le_rfl) le_rfl).trans_eq ?_
      unfold timeMotionFactor
      ring

end ParticleReview.Shrinking
