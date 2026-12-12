module

public import KernelComparison
public import PopulationBalance
import BirthMartingale

/-! # Expected mass of the historical records under the sampler law -/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- Before the first event each label is a prior draw under the row law. -/
theorem measurePreserving_initial_label (D : SamplerData d) (n : ℕ) (i : Label n) :
    MeasurePreserving (fun ω : Noise D n => ω.1 i) (runLaw D n) D.prior :=
  (measurePreserving_eval (fun _ : Label n => D.prior) i).comp
    (measurePreserving_fst (ν := Measure.infinitePi fun _ : ℕ => eventLaw D n))

theorem recordMean_succ (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    recordMean M n ω (k+1) f =
      recordMean M n ω k f + f (birth M.toSamplerData n ω (k+1)) / population n := by
  simp only [recordMean, Finset.sum_range_succ, add_div, add_assoc]

private theorem integrable_initial_test (M : Model d) (n : ℕ) (i : Label n) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω : Noise M.toSamplerData n => f (ω.1 i)) (runLaw M.toSamplerData n) :=
  .of_bound (hf.comp (measurePreserving_initial_label M.toSamplerData n i).measurable).aestronglyMeasurable
    C (ae_of_all _ fun ω => hb (ω.1 i))

theorem integrable_recordMean (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω => recordMean M n ω k f) (runLaw M.toSamplerData n) := by
  induction k with
  | zero =>
    simpa [recordMean, liveMean, live] using
      (integrable_finsetSum Finset.univ fun i _ => integrable_initial_test M n i hf hb).div_const (n+2 : ℝ)
  | succ k ih =>
    simp only [recordMean_succ]
    exact ih.add ((massBirthLaw M n k f hf ⟨C, hb⟩).2.1.div_const _)

/-- The expected initial record mean is exactly the prior integral. -/
theorem integral_recordMean_zero (M : Model d) (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, recordMean M n ω 0 f ∂runLaw M.toSamplerData n) = ∫ x, f x ∂M.prior := by
  have hlabel (i : Label n) :
      (∫ ω : Noise M.toSamplerData n, f (ω.1 i) ∂runLaw M.toSamplerData n) = ∫ x, f x ∂M.prior := by
    have h := measurePreserving_initial_label M.toSamplerData n i
    change _ = ∫ x, f x ∂M.toSamplerData.prior
    rw [← h.map_eq, integral_map h.measurable.aemeasurable hf.aestronglyMeasurable]
  simp only [recordMean, Finset.range_zero, Finset.sum_empty, zero_div, add_zero, liveMean, live]
  rw [integral_div, integral_finsetSum _ (fun i _ => integrable_initial_test M n i hf hb)]
  simp [hlabel, Label, nsmul_eq_mul]
  field_simp

/-- The next survivor prediction is bounded on each run by the envelope
averaged over all historical records, with the exact survivor denominator. -/
theorem survivorBirthMean_div_le_record (M : Model d) (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    survivorBirthMean M.toSamplerData (live M.toSamplerData n ω k) (ω.2 k).1 f / population n ≤
      recordMean M n ω k ((attemptEnvelope M)^[M.T] f) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let E := (attemptEnvelope M)^[M.T] f
  obtain ⟨_, hpE, _⟩ := iterate_attemptEnvelope_properties M M.T hf hp hb
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  have hsum : (∑ j : Fin (n+1), replacementTest M (M.mass (X i)) f (X (i.succAbove j))) ≤
      ∑ j : Label n, E (X j) := by
    calc
      _ ≤ ∑ j : Fin (n+1), E (X (i.succAbove j)) :=
        Finset.sum_le_sum fun _ _ => iterate_attemptTest_le_envelope M _ M.T hf hp hb _
      _ ≤ _ := by
        rw [Fin.sum_univ_succAbove (fun j => E (X j)) i]
        exact le_add_of_nonneg_left (hpE (X i))
  have hpop : 0 ≤ population n := by unfold population; positivity
  have hlive : liveMean D n ω k E ≤ recordMean M n ω k E := by
    rw [recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hpE _) hpop)
  change survivorBirthMean D X (ω.2 k).1 f / population n ≤ _
  change (∑ j : Fin (n+1), walkTest M.toSamplerData (M.likelihood (X i)) f (X (i.succAbove j))) /
    (n+1 : ℝ) / population n ≤ _
  simp only [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ f hf hb]
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hsum hpop).trans hlive) (by positivity)

/-- Averaging over the row, the next birth divided by the population is bounded by
the expected historical envelope mean divided by the survivor count. -/
private theorem integral_birth_div_le_record (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, f (birth M.toSamplerData n ω (k+1)) / population n ∂runLaw M.toSamplerData n) ≤
      (∫ ω, recordMean M n ω k ((attemptEnvelope M)^[M.T] f) ∂runLaw M.toSamplerData n) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let E := (attemptEnvelope M)^[M.T] f
  let P (ω : Noise D n) := survivorBirthMean D (live D n ω k) (ω.2 k).1 f
  obtain ⟨hE, _, hbE⟩ := iterate_attemptEnvelope_properties M M.T hf hp hb
  have hP : Integrable P (runLaw D n) :=
    integrable_condExp.congr (condExp_birth D n k f hf ⟨C, hb⟩)
  have heq : (∫ ω, f (birth D n ω (k+1)) ∂runLaw D n) = ∫ ω, P ω ∂runLaw D n := by
    exact (integral_condExp ((deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _))).symm.trans
      (integral_congr_ae (condExp_birth D n k f hf ⟨C, hb⟩))
  rw [integral_div, heq, ← integral_div, ← integral_div]
  apply integral_mono (hP.div_const _) ((integrable_recordMean M n k hE hbE).div_const _)
  intro ω
  exact survivorBirthMean_div_le_record M n k ω hf hp hb

/-- For bounded nonnegative Borel tests, every completed birth adds at most a factor
1 + 2^T/(N−1) to the record mean bound under the row's actual sampler law. -/
theorem integral_recordMean_le (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, recordMean M n ω k f ∂runLaw M.toSamplerData n) ≤
      (1 + (2 : ℝ) ^ M.T / (n+1)) ^ k * ∫ x, f x ∂M.prior := by
  induction k generalizing f C with
  | zero => simpa using (integral_recordMean_zero M n hf hb).le
  | succ k ih =>
    let E := (attemptEnvelope M)^[M.T] f
    obtain ⟨hE, hpE, hbE⟩ := iterate_attemptEnvelope_properties M M.T hf hp hb
    have hI := (massBirthLaw M n k f hf ⟨C, hb⟩).2.1
    simp only [recordMean_succ]
    rw [integral_add (integrable_recordMean M n k hf hb) (hI.div_const _)]
    have hbirth := (integral_birth_div_le_record M n k hf hp hb).trans
      (div_le_div_of_nonneg_right (ih hE hpE hbE) (by positivity))
    rw [integral_iterate_attemptEnvelope M M.T hf hp hb] at hbirth
    apply (add_le_add (ih hf hp hb) hbirth).trans_eq
    rw [pow_succ]
    ring


/-- Borel-set version of the mean record bound, counting every occurrence of each position. -/
theorem integral_recordMean_indicator_le (M : Model d) (n k : ℕ) {s : Set (Point d)} (hs : MeasurableSet s) :
    (∫ ω, recordMean M n ω k (s.indicator 1) ∂runLaw M.toSamplerData n) ≤
      (1 + (2 : ℝ) ^ M.T / (n+1)) ^ k * M.prior.real s := by
  have hb (x : Point d) : |s.indicator (1 : Point d → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [integral_indicator_one hs] using integral_recordMean_le M n k (measurable_one.indicator hs)
    (Set.indicator_nonneg (fun x _ => zero_le_one)) hb

/-- The row-dependent mean growth factor through the ceiling of N H. -/
theorem recordGrowth_le_horizon (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) :
    (1 + (2 : ℝ) ^ M.T / (n+1)) ^ k ≤ Real.exp ((2 : ℝ)^M.T * (2*H+1)) := by
  let A := (2 : ℝ) ^ M.T
  have hA : 0 ≤ A := pow_nonneg zero_le_two _
  have hn : 0 < (n+1 : ℝ) := by positivity
  have hceil := Nat.ceil_lt_add_one (mul_nonneg (show 0 ≤ population n by unfold population; positivity) hH)
  have hk' : (k : ℝ) ≤ population n * H + 1 := (Nat.cast_le.mpr hk).trans hceil.le
  have hr : (k : ℝ) / (n+1) ≤ 2*H+1 := by
    apply (div_le_iff₀ hn).mpr (hk'.trans ?_)
    unfold population
    nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) hH, Nat.cast_nonneg (α := ℝ) n]
  change (1 + A / (n+1)) ^ k ≤ Real.exp (A * (2*H+1))
  calc
    _ ≤ (Real.exp (A / (n+1))) ^ k := pow_le_pow_left₀ (by positivity)
      ((add_comm ..).le.trans (Real.add_one_le_exp _)) _
    _ = Real.exp ((k : ℝ) * (A / (n+1))) := (Real.exp_nat_mul _ _).symm
    _ ≤ _ := Real.exp_le_exp.mpr (by
      simpa only [div_eq_mul_inv, mul_left_comm, mul_assoc] using mul_le_mul_of_nonneg_left hr hA)

/-- At every event up to the ceiling of N H, the expectation bound is uniform over all rows. -/
theorem integral_recordMean_le_horizon (M : Model d) (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, recordMean M n ω k f ∂runLaw M.toSamplerData n) ≤
      Real.exp ((2 : ℝ)^M.T * (2*H+1)) * ∫ x, f x ∂M.prior := by
  exact (integral_recordMean_le M n k hf hp hb).trans (mul_le_mul_of_nonneg_right (recordGrowth_le_horizon M n k hH hk) (integral_nonneg hp))

end NestedSampling
