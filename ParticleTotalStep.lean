module

public import ParticleReports
public import MarkedCompleted

/-! # Exact completed quadrature for scheduled rows

The exact-width analogue of G5.53 with a signed mark. Splitting the increment at the survivor prediction
allows the predictive term to carry the exact shell width. This keeps the
right endpoint on the innovation and leaves a bounded quadrature error.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def gridTotal (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  (∑ j ∈ Finset.range k, eventWeight n (j+1) * g (S.deleted n ω (j+1))) +
    remainingWeight n k * S.liveMean n ω k g

theorem totalAt_gaussian (M : Model d) (t : ℝ) (g : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) :
    totalAt (.gaussian M) t g n ω = markedTotal M n ω (completed n t) g := by
  simp only [totalAt, markedTotal, markedDeadSum, RefreshSchedule.gaussian_liveMean,
    RefreshSchedule.gaussian_deleted]

@[simp] theorem gridTotal_zero (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    gridTotal S g n ω 0 = liveMean M.toSamplerData n ω 0 g := by
  simp [gridTotal, remainingWeight, RefreshSchedule.liveMean, RefreshSchedule.live, liveMean, live]

@[simp] theorem totalAt_zero (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    totalAt S 0 g n ω = liveMean M.toSamplerData n ω 0 g := by
  change gridTotal S g n ω (completed n 0) = _
  simp [completed]

@[simp] theorem totalAt_one (t : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    totalAt S t (fun _ => 1) n ω = 1 := by
  have hN : (n:ℝ)+2 ≠ 0 := by positivity
  simp [totalAt, RefreshSchedule.liveMean, Label, hN, sum_eventWeight]

theorem measurable_totalAt (t : ℝ) {g : Point d → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable (totalAt S t g n) := by
  unfold totalAt RefreshSchedule.liveMean
  exact (Finset.measurable_fun_sum _ (fun _ _ =>
    (hg.comp (S.measurable_deleted n _)).const_mul _)).add
    (((Finset.measurable_fun_sum _ (fun i _ =>
      hg.comp ((measurable_pi_apply i).comp (S.measurable_live n _)))).div_const _).const_mul _)

/-- Pathwise one-event identity. The live term at k+1 is after replacement. -/
theorem gridTotal_succ_sub (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal S g n ω (k+1) - gridTotal S g n ω k =
      (remainingWeight n (k+1) / population n) *
        (g (S.birth n ω (k+1)) - S.liveMean n ω k g) +
      (eventWeight n (k+1) - remainingWeight n (k+1) / population n) *
        (g (S.deleted n ω (k+1)) - S.liveMean n ω k g) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs : S.liveMean n ω (k+1) g - S.liveMean n ω k g =
      (g (S.birth n ω (k+1)) - g (S.deleted n ω (k+1))) / population n := by
    rw [eq_div_iff hN.ne', mul_comm]
    exact S.population_mul_liveMean_succ_sub n ω k g
  simp only [gridTotal, Finset.sum_range_succ, eventWeight, Nat.add_sub_cancel]
  linear_combination remainingWeight n (k+1) * hs

/-- Physical prediction minus the live mean just before the event. -/
def predictiveGap (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 g - S.liveMean n ω k g

def widthError (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  ∑ j ∈ Finset.range k,
    (eventWeight n (j+1) - remainingWeight n (j+1) / population n) *
      (g (S.deleted n ω (j+1)) - survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 g)

private theorem innovation_mul (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (c : ℝ) :
    S.birthInnovation n k (fun x => c * g x) ω = c * S.birthInnovation n k g ω := by
  simp only [RefreshSchedule.birthInnovation, survivorRefreshMean, refreshProduct_const_mul,
    ← Finset.mul_sum]
  ring

/-- Exact exponential widths multiply the full prediction gap. The innovation
test is evaluated at the right endpoint, including the final completed birth. -/
theorem gridTotal_eq_prediction (g : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridTotal S g n ω k =
      liveMean M.toSamplerData n ω 0 g +
      (∑ j ∈ Finset.range k, S.birthInnovation n j
        (fun x => r (((j+1:ℕ):ℝ) / population n) * g x) ω) / population n +
      (∑ j ∈ Finset.range k, eventWeight n (j+1) * predictiveGap S g n ω j) +
      widthError S g n ω k := by
  induction k with
  | zero => simp [widthError]
  | succ k ih =>
    have hw (j : ℕ) : r ((j:ℝ) / population n) = remainingWeight n j := by
      simp [r, remainingWeight, population, neg_div]
    rw [← sub_add_cancel (gridTotal S g n ω (k+1)) (gridTotal S g n ω k),
      gridTotal_succ_sub, ih, Finset.sum_range_succ, Finset.sum_range_succ, widthError,
      widthError, Finset.sum_range_succ, innovation_mul, hw]
    simp only [predictiveGap, RefreshSchedule.birthInnovation]
    ring

theorem abs_predictiveGap_le {g : Point d → ℝ} {C : ℝ} (hb : ∀ x, |g x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |predictiveGap S g n ω k| ≤ 2*C := by
  rw [predictiveGap, two_mul]
  refine (abs_sub ..).trans (add_le_add (S.abs_survivorRefreshMean_le _ _ hb) ?_)
  rw [RefreshSchedule.liveMean, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+2),
    div_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun _ _ => hb _)).trans_eq
    (by simp [Label, mul_comm]))

theorem abs_widthError_le {g : Point d → ℝ} {C : ℝ} (hb : ∀ x, |g x| ≤ C)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    |widthError S g n ω k| ≤ 2*C / population n := by
  have hC := (abs_nonneg _).trans (hb 0)
  have hN : 0 < population n := by unfold population; positivity
  obtain ⟨hf,he⟩ := widthFactor_relative_bounds n
  have hrel : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  unfold widthError
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  calc
    _ ≤ ∑ j ∈ Finset.range k, eventWeight n (j+1) * (2*C / population n) := by
      apply Finset.sum_le_sum
      intro j _
      have hw : remainingWeight n (j+1) / population n =
          (widthFactor n)⁻¹ * eventWeight n (j+1) := by
        rw [eventWeight_eq_g5 n _ (by omega), ← mul_assoc,
          inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne', one_mul]
        rfl
      have hpos := (eventWeight_succ_pos n j).le
      rw [hw, ← one_sub_mul, abs_mul, abs_of_nonneg (mul_nonneg hrel hpos)]
      refine (mul_le_mul (mul_le_mul_of_nonneg_right he hpos)
        ((abs_sub ..).trans (add_le_add (hb _) (S.abs_survivorRefreshMean_le _ _ hb)))
        (abs_nonneg _) (by positivity)).trans_eq ?_
      ring
    _ ≤ _ := by
      rw [← Finset.sum_mul, sum_eventWeight]
      exact mul_le_of_le_one_left (by positivity) (sub_le_self _ (Real.exp_pos _).le)

end ParticleReview
