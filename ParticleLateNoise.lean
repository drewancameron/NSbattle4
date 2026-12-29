module

public import ParticleShrinkingInfinite
public import RefreshNoiseMoment

/-! # Decomposition of late increments of completed signed totals

The prediction term keeps the exact deletion width, including at the
last completed event. The centred birth uses the discount at the right
endpoint. The residual width correction has a deterministic bound on
the full tail after any event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B : ℝ}

/-- The discounted birth increment from j through k on the root-population
scale. It is zero if k ≤ j. For bounded measurable f, the martingale
property is proved in ParticleLateNoiseMoment. -/
def lateNoise (f : Point d → ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (∑ i ∈ Finset.Ico j k, S.birthInnovation n i
    (fun x => r (((i+1:ℕ):ℝ) / population n) * f x) ω) / Real.sqrt (population n)

/-- The full physical prediction minus the pre-event live mean, with
the original event weights. -/
def latePredictive (f : Point d → ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) *
    ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * predictiveGap S f n ω i

def lateWidth (f : Point d → ℝ) (n j k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (widthError S f n ω k - widthError S f n ω j)

theorem gridTotal_late (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    {j k : ℕ} (hjk : j ≤ k) :
    Real.sqrt (population n) * (gridTotal S f n ω k - gridTotal S f n ω j) =
      lateNoise S f n j k ω + latePredictive S f n j k ω + lateWidth S f n j k ω := by
  have hN : 0 < population n := by unfold population; positivity
  have he (a : ℝ) : Real.sqrt (population n) * (a / population n) =
      a / Real.sqrt (population n) := by
    field_simp
    rw [Real.sq_sqrt hN.le]; ring
  rw [gridTotal_eq_prediction,gridTotal_eq_prediction,add_sub_add_comm,add_sub_add_comm,
    add_sub_add_left_eq_sub,← sub_div,mul_add,mul_add,he,lateNoise,latePredictive,lateWidth,
    Finset.sum_Ico_eq_sub _ hjk,Finset.sum_Ico_eq_sub _ hjk]

theorem eventWeight_Ico_le (n j k : ℕ) :
    ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) ≤ remainingWeight n j := by
  rcases le_total j k with h|h
  · rw [Finset.sum_Ico_eq_sub _ h,sum_eventWeight,sum_eventWeight]
    linarith only [show 0 < remainingWeight n k from Real.exp_pos _]
  · rw [Finset.Ico_eq_empty_of_le h, Finset.sum_empty]
    exact (Real.exp_pos _).le

theorem remainingWeight_succ_le_width (n i : ℕ) :
    remainingWeight n (i+1) ≤ population n * eventWeight n (i+1) := by
  have hN : 0 < population n := by unfold population; positivity
  rw [mul_comm, ← div_le_iff₀ hN,eventWeight_eq_g5 n _ (by omega)]
  exact le_mul_of_one_le_left (div_nonneg (Real.exp_pos _).le hN.le)
    (widthFactor_relative_bounds n).1

/-- The exact-width correction after j is suppressed by both the
remaining weight at j and the inverse square root of population. -/
theorem abs_lateWidth_le (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) {j k : ℕ} (hjk : j ≤ k) :
    |lateWidth S f n j k ω| ≤ 2 * B * remainingWeight n j / Real.sqrt (population n) := by
  have hB := (abs_nonneg _).trans (bf 0)
  have hN : 0 < population n := by unfold population; positivity
  obtain ⟨hf,he⟩ := widthFactor_relative_bounds n
  have hrel : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  rw [lateWidth,abs_mul,abs_of_nonneg (Real.sqrt_nonneg _),widthError,widthError,
    ← Finset.sum_Ico_eq_sub _ hjk]
  refine (mul_le_mul_of_nonneg_left (Finset.abs_sum_le_sum_abs ..) (Real.sqrt_nonneg _)).trans ?_
  calc
    _ ≤ Real.sqrt (population n) *
        ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * (2*B / population n) := by
      apply mul_le_mul_of_nonneg_left _ (Real.sqrt_nonneg _)
      apply Finset.sum_le_sum
      intro i _
      have hw : remainingWeight n (i+1) / population n =
          (widthFactor n)⁻¹ * eventWeight n (i+1) := by
        rw [eventWeight_eq_g5 n _ (by omega),← mul_assoc,
          inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne',one_mul]
        rfl
      have hpos := (eventWeight_succ_pos n i).le
      rw [hw,← one_sub_mul,abs_mul,abs_of_nonneg (mul_nonneg hrel hpos)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right he hpos)
        ((abs_sub ..).trans (add_le_add (bf _) (S.abs_survivorRefreshMean_le _ _ bf)))
        (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ ≤ Real.sqrt (population n) * (remainingWeight n j * (2*B / population n)) := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right (eventWeight_Ico_le n j k)
        (by positivity)) (Real.sqrt_nonneg _)
    _ = _ := by field_simp; rw [Real.sq_sqrt hN.le]; ring

end ParticleReview.Shrinking
