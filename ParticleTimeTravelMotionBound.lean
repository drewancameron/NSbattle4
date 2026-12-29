module

public import ParticleTimeTravelMotionDefs
public import ParticleTimeTravelMotionFresh

/-! # Conditional bound for the maximum ancestral travel

Accumulate the exponential of every newborn's ancestral length without
subtracting deaths. The live sum is dominated by that record total.
Averaging over the survivor code therefore costs a factor of at most
one plus the raw exponential moment divided by the survivor count.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (n j : ℕ)

private def motionTotal : ℕ → Noise M.toSamplerData n → ℝ
  | 0, _ => population n
  | k+1, ω => motionTotal k ω + exp (timeMotionChild M n j k ω)

private theorem motion_live_le (k : ℕ) (ω : Noise M.toSamplerData n) :
    (∑ b, exp (timeMotionLength M n j k ω b)) ≤ motionTotal M n j k ω := by
  induction k with
  | zero => simp [motionTotal,timeMotionLength,Label,population]
  | succ k ih =>
    let v := victimLabel (.gaussian M) n (j+k) ω
    rw [Fin.sum_univ_succAbove _ v] at ih ⊢
    rw [motionTotal,timeMotionLength_succ]
    simp only [v,Function.update_self,Function.update_of_ne (Fin.succAbove_ne _ _)]
    rw [add_comm]
    exact add_le_add ((le_add_of_nonneg_left (exp_pos _).le).trans ih) le_rfl

private theorem motion_exp_le (k : ℕ) (ω : Noise M.toSamplerData n) :
    exp (timeMotion M n j k ω) ≤ motionTotal M n j k ω := by
  induction k with
  | zero => simp [timeMotion,motionTotal,population]; linarith [Nat.cast_nonneg (α := ℝ) n]
  | succ k ih =>
    rw [timeMotion,motionTotal]
    rcases le_total (timeMotion M n j k ω) (timeMotionChild M n j k ω) with h|h
    · rw [max_eq_right h]
      exact le_add_of_nonneg_left ((exp_pos _).le.trans ih)
    rw [max_eq_left h]
    exact ih.trans (le_add_of_nonneg_right (exp_pos _).le)

private theorem motion_child_bound (k : ℕ)
    (hi : Integrable (motionTotal M n j k) (runLaw M.toSamplerData n))
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    Integrable (fun ω => exp (timeMotionChild M n j k ω)) (runLaw M.toSamplerData n) ∧
    (∫ ω in A, exp (timeMotionChild M n j k ω) ∂runLaw M.toSamplerData n) ≤
      (∫ ω in A, motionTotal M n j k ω ∂runLaw M.toSamplerData n) *
        (timeMotionCost M / (n+1:ℝ)) := by
  let P := runLaw M.toSamplerData n
  let v := victimLabel (.gaussian M) n (j+k)
  let W := fun (a : Fin (n+1)) ω => exp (timeMotionLength M n j k ω ((v ω).succAbove a))
  have hf :=
    (deletionSigma_le_completed_succ M.toSamplerData n (j+k)).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hm (a) : Measurable[deletionSigma M.toSamplerData n (j+k)] (W a) := by
    have hv := (measurable_of_countable (fun i : Label n => i.succAbove a)).comp
      (measurable_victimLabel (.gaussian M) n (j+k))
    have hl := (measurable_timeMotionLength M n j k).mono
      (completed_le_deletionSigma M.toSamplerData n (j+k)) le_rfl
    exact ((measurable_from_prod_countable_left (f := fun p : (Label n → ℝ) × Label n =>
      p.1 p.2) measurable_pi_apply).comp (hl.prodMk hv)).exp
  have hs (ω) : ∑ a, W a ω ≤ motionTotal M n j k ω := by
    refine le_trans ?_ (motion_live_le M n j k ω)
    rw [Fin.sum_univ_succAbove _ (v ω)]
    exact le_add_of_nonneg_left (exp_pos _).le
  have hw (a) : Integrable (W a) P := by
    refine hi.mono_nonneg ((hm a).mono hf le_rfl).aestronglyMeasurable
      (ae_of_all _ fun _ => (exp_pos _).le) (ae_of_all _ fun ω => ?_)
    exact (Finset.single_le_sum (f := fun a => W a ω) (fun _ _ => (exp_pos _).le)
      (Finset.mem_univ a)).trans (hs ω)
  have hA' : MeasurableSet[deletionSigma M.toSamplerData n (j+k)] A := (completed_le_deletionSigma M.toSamplerData n (j+k)) _
    ((completedFiltration M.toSamplerData n).mono (Nat.le_add_right ..) _ hA)
  obtain ⟨hI,hEq⟩ := time_motion_fresh M n (j+k) W hm hw A hA'
  simp only [timeMotionChild,exp_add]
  refine ⟨hI,hEq.trans_le (mul_le_mul_of_nonneg_right ?_
    (div_nonneg (timeMotionCost_pos M).le (by positivity)))⟩
  exact integral_mono (integrable_finsetSum _ fun a _ => (hw a).restrict) hi.restrict hs

private theorem motion_total_bound (k : ℕ)
    (A : Set (Noise M.toSamplerData n)) (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    Integrable (motionTotal M n j k) (runLaw M.toSamplerData n) ∧
    (∫ ω in A, motionTotal M n j k ω ∂runLaw M.toSamplerData n) ≤
      population n * exp (2 * timeMotionCost M * k / population n) *
        (runLaw M.toSamplerData n).real A := by
  have hn : 0 < population n := by unfold population; positivity
  have hc := timeMotionCost_pos M
  induction k with
  | zero =>
    refine ⟨integrable_const _,?_⟩
    simp [motionTotal,smul_eq_mul,mul_comm]
  | succ k ih =>
    obtain ⟨hi,he⟩ := motion_child_bound M n j k ih.1 A hA
    have ht : (1:ℝ) + timeMotionCost M / (n+1:ℝ) ≤ exp (2 * timeMotionCost M / population n) := by
      rw [add_comm]
      refine le_trans (add_le_add_left ?_ _) (add_one_le_exp _)
      rw [div_le_div_iff₀ (by positivity) hn]
      unfold population
      nlinarith only [mul_nonneg hc.le (Nat.cast_nonneg (α := ℝ) n)]
    refine ⟨ih.1.add hi,?_⟩
    simp only [motionTotal]
    rw [integral_add ih.1.restrict hi.restrict]
    refine (add_le_add le_rfl he).trans ?_
    rw [← mul_one_add]
    refine (mul_le_mul ih.2 ht (by positivity) (by positivity)).trans_eq ?_
    rw [Nat.cast_succ,mul_add,mul_one,add_div,exp_add]
    ring

theorem integrable_exp_timeMotion (k : ℕ) :
    Integrable (fun ω => exp (timeMotion M n j k ω)) (runLaw M.toSamplerData n) := by
  refine (motion_total_bound M n j k univ MeasurableSet.univ).1.mono_nonneg
    (((measurable_timeMotion M n j k).mono ((completedFiltration M.toSamplerData n).le _)
      le_rfl).exp.aestronglyMeasurable) (ae_of_all _ fun _ => (exp_pos _).le) ?_
  exact ae_of_all _ (motion_exp_le M n j k)

/-- Bound (2) for any number k of births after any completed event j,
tested on any event known at j. -/
theorem time_motion_bound (k : ℕ) (A : Set (Noise M.toSamplerData n))
    (hA : MeasurableSet[completedFiltration M.toSamplerData n j] A) :
    (∫ ω in A, exp (timeMotion M n j k ω) ∂runLaw M.toSamplerData n) ≤
      population n * exp (2 * timeMotionCost M * k / population n) *
        (runLaw M.toSamplerData n).real A := by
  obtain ⟨hi,he⟩ := motion_total_bound M n j k A hA
  exact (integral_mono (integrable_exp_timeMotion M n j k).restrict hi.restrict
    (motion_exp_le M n j k)).trans he

end ParticleReview.Shrinking
