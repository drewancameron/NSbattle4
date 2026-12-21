module

public import ParticleG3TotalBound
public import ParticleG3Seed

/-! # G3. Replacing the fitted survivor mean in the total score

At each event, the discrepancy from a deterministic centring has just two
parts. The difference of the means multiplies the centred seed increment.
The discrepancy between the exact width and the survivor coefficient
multiplies a centred surviving sum and the deleted family's centred mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C t : ℝ}

/-- The unit correction is the centred seed increment plus the signed
victim-versus-survivor discrepancy at the exact exponential width. -/
theorem familyTotal_one_seed (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    familyTotal S n (k+1) a ω (fun _ => 1) - familyTotal S n k a ω (fun _ => 1) =
      remainingWeight n (k+1) * seedInnovation S n k a ω +
      ((n+1:ℝ)*eventWeight n (k+1) - remainingWeight n (k+1)) *
        (familyLoss S n k a ω - seedShare S n k a ω) := by
  rw [familyTotal_one_succ_sub, seedInnovation, seedShare]
  simp only [population, eventWeight, Nat.add_sub_cancel]
  field_simp
  ring

theorem familyTotal_one_seed_error (n k : ℕ) :
    |(n+1:ℝ) * eventWeight n (k+1) - remainingWeight n (k+1)| ≤ 1 / population n := by
  have h : (n+1:ℝ) * eventWeight n (k+1) - remainingWeight n (k+1) =
      -(remainingWeight n k - population n * eventWeight n (k+1)) := by
    simp only [eventWeight, Nat.add_sub_cancel, population]
    ring
  rw [h, abs_neg, abs_of_nonneg (unitWidth_gap n k).1]
  exact (unitWidth_gap n k).2

theorem survivorMean_post (n k : ℕ) (ω : Noise M.toSamplerData n) (g : Point d → ℝ) :
    survivorMean S n k ω g - S.liveMean n ω (k+1) g =
      (survivorMean S n k ω g - g (S.birth n ω (k+1))) / population n := by
  have hN : 0 < population n := by unfold population; positivity
  rw [eq_div_iff hN.ne']
  have he : survivorMean S n k ω g * (n+1:ℝ) =
      population n * S.liveMean n ω k g - g (S.deleted n ω (k+1)) := by
    rw [survivorMean_eq,div_mul_cancel₀ _ (by positivity)]
  have hi := S.population_mul_liveMean_succ_sub n ω k g
  unfold population at *
  linear_combination he - hi

def totalStepError (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (g : Point d → ℝ) (m : ℝ) :=
  totalScore S n (k+1) a ω g - totalScore S n k a ω g -
    (remainingWeight n (k+1) * familyIncrement S n k a ω * (g (S.birth n ω (k+1)) - m) -
      remainingWeight n (k+1) / (n+1:ℝ) *
        (familySurvivor S n k a ω g - m * familySurvivorCount S n k a ω))

private theorem step_algebra (n k : ℕ) (z p d b F c v m : ℝ) :
    let w := remainingWeight n (k+1)
    let Δ := eventWeight n (k+1)
    let D := remainingWeight n k - population n * Δ
    (population n * Δ - remainingWeight n k) * z * (d - v) +
      w * p * (b - v) - Δ * (F - v*c) -
      (w * p * (b - m) - w/(n+1:ℝ) * (F - m*c)) =
    D * ((F - v*c) / (n+1:ℝ) - z * (d - v)) +
      w * (m - v) * (p - c/(n+1:ℝ)) := by
  simp only [eventWeight, Nat.add_sub_cancel, population]
  field_simp
  ring

theorem totalStepError_eq (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n)
    (g : Point d → ℝ) (m : ℝ) :
    totalStepError S n k a ω g m =
      (remainingWeight n k - population n * eventWeight n (k+1)) *
        ((familySurvivor S n k a ω g - survivorMean S n k ω g * familySurvivorCount S n k a ω) /
            (n+1:ℝ) -
          familyLoss S n k a ω * (g (S.deleted n ω (k+1)) - survivorMean S n k ω g)) +
      remainingWeight n (k+1) * (m - survivorMean S n k ω g) * seedInnovation S n k a ω := by
  rw [totalStepError, totalScore_succ_sub]
  exact step_algebra n k _ _ _ _ _ _ _ _

/-- Absolute step error, retaining the actual incidence indicators. -/
theorem totalStepError_bound (bg : ∀ x, |g x| ≤ C) (n k : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) (m : ℝ) :
    |totalStepError S n k a ω g m| ≤
      (4*C / population n + |S.liveMean n ω (k+1) g - m|) *
      (familyLoss S n k a ω + familyIncrement S n k a ω + seedShare S n k a ω) := by
  have hC := (abs_nonneg _).trans (bg 0)
  have hN : 0 < population n := by unfold population; positivity
  have hv : 0 ≤ remainingWeight n (k+1) := (Real.exp_pos _).le
  have hv1 : remainingWeight n (k+1) ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (by positivity)) (by positivity))
  have hl := familyLoss_nonneg S n k a ω
  have hi := (familyIncrement_bounds S n k a ω).1
  have hs := seedShare_nonneg S n k a ω
  have he := unitWidth_gap n k
  have hmark x : |g x - survivorMean S n k ω g| ≤ 2*C :=
    (abs_sub ..).trans ((add_le_add (bg x) (abs_survivorMean S bg n k ω)).trans_eq
      (two_mul _).symm)
  have hm : |m - survivorMean S n k ω g| ≤ |S.liveMean n ω (k+1) g - m| + 2*C / population n := by
    apply (abs_sub_le _ (S.liveMean n ω (k+1) g) _).trans
    rw [abs_sub_comm m, abs_sub_comm _ (survivorMean ..), survivorMean_post,
      abs_div, abs_of_pos hN, abs_sub_comm (survivorMean ..)]
    exact add_le_add le_rfl (div_le_div_of_nonneg_right (hmark _) hN.le)
  have hf : |(familySurvivor S n k a ω g - survivorMean S n k ω g * familySurvivorCount S n k a ω) /
        (n+1:ℝ) - familyLoss S n k a ω * (g (S.deleted n ω (k+1)) - survivorMean S n k ω g)| ≤
        2*C * (seedShare S n k a ω + familyLoss S n k a ω) := by
    apply (abs_sub ..).trans
    rw [abs_div, abs_of_pos (by positivity : 0 < (n+1:ℝ)), abs_mul, abs_of_nonneg hl]
    exact (add_le_add (div_le_div_of_nonneg_right (survivor_deviation_bound S bg n k a ω)
      (by positivity)) (mul_le_mul_of_nonneg_left (hmark _) hl)).trans_eq
        (by unfold seedShare; ring)
  have hη : |seedInnovation S n k a ω| ≤ familyIncrement S n k a ω + seedShare S n k a ω :=
    (abs_sub ..).trans_eq (by rw [abs_of_nonneg hi, abs_of_nonneg hs])
  rw [totalStepError_eq]
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_nonneg he.1, abs_mul, abs_mul, abs_of_nonneg hv]
  apply (add_le_add (mul_le_mul he.2 hf (abs_nonneg _) (by positivity))
    (mul_le_mul ((mul_le_of_le_one_left (abs_nonneg _) hv1).trans hm) hη
      (abs_nonneg _) (by positivity))).trans
  linear_combination (2*C / population n + |S.liveMean n ω (k+1) g - m|) * hl +
    (2*C / population n) * hi

private theorem total_incidences (ht : 0 ≤ t) (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    (∑ j ∈ Finset.range (completed n t),
      (familyLoss S n j a ω + familyIncrement S n j a ω + seedShare S n j a ω)) ≤
      (4+2*t) * familyRecordCount S n (completed n t) a ω := by
  let k := completed n t
  have hl : ∑ j ∈ Finset.range k, familyLoss S n j a ω ≤ familyRecordCount S n k a ω := by
    have he := familyRecord_eq_live_add_deleted S n k a ω (fun _ => 1)
    simp only [familyRecord_one, familyLive_one, mul_one] at he
    rw [he]
    exact le_add_of_nonneg_left (familyLiveCount_nonneg S n k a ω)
  have hi : ∑ j ∈ Finset.range k, familyIncrement S n j a ω ≤ familyRecordCount S n k a ω :=
    le_add_of_nonneg_left zero_le_one
  have hq := (abs_le.mp (seedControl_bound S ht n k le_rfl a ω)).1
  rw [seedControl_eq] at hq
  rw [Finset.sum_add_distrib, Finset.sum_add_distrib]
  unfold k at *
  linarith

theorem totalScore_live_error (hrev : S.Reversible) (ht : 0 ≤ t) (hg : Measurable g)
    (bg : ∀ x, |g x| ≤ C) (n : ℕ) (ω : Noise M.toSamplerData n) {k : ℕ}
    (hk : k ≤ completed n t) :
    |S.liveMean n ω k g - fluidLiveMean M (familyGrid n k) g| ≤
      supError t (fun ω s => S.liveMean n ω (completed n s) g - fluidLiveMean M s g) ω := by
  have hN : 0 < population n := by unfold population; positivity
  have he : completed n (familyGrid n k) = k := by
    simp [completed, familyGrid, mul_div_cancel₀ _ hN.ne']
  have h := le_ciSup ((liveMean_uniform S hrev ht hg bg).1 n ω)
    (⟨familyGrid n k, familyGrid_mem ht hk⟩ : ClockInterval t)
  simpa only [he, supError] using h

theorem totalStepError_sum (hrev : S.Reversible) (ht : 0 ≤ t) (hg : Measurable g)
    (bg : ∀ x, |g x| ≤ C) (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    |∑ j ∈ Finset.range (completed n t),
      totalStepError S n j a ω g (fluidLiveMean M (familyGrid n (j+1)) g)| ≤
      (4*C / population n +
        supError t (fun ω s => S.liveMean n ω (completed n s) g - fluidLiveMean M s g) ω) *
        ((4+2*t) * familyRecordCount S n (completed n t) a ω) := by
  have hC := (abs_nonneg _).trans (bg 0)
  have hN : 0 < population n := by unfold population; positivity
  let E := supError t (fun ω s => S.liveMean n ω (completed n s) g - fluidLiveMean M s g) ω
  have hE : 0 ≤ E := Real.iSup_nonneg fun _ => abs_nonneg _
  apply (Finset.abs_sum_le_sum_abs ..).trans
  apply le_trans _ (mul_le_mul_of_nonneg_left (total_incidences S ht n a ω)
    (show 0 ≤ 4*C / population n + E by positivity))
  rw [Finset.mul_sum]
  refine Finset.sum_le_sum fun j hj => (totalStepError_bound S bg n j a ω _).trans ?_
  exact mul_le_mul_of_nonneg_right (add_le_add le_rfl
    (totalScore_live_error S hrev ht hg bg n ω (Finset.mem_range.mp hj)))
    (add_nonneg (add_nonneg (familyLoss_nonneg S n j a ω) (familyIncrement_bounds S n j a ω).1)
      (seedShare_nonneg S n j a ω))

end ParticleReview
