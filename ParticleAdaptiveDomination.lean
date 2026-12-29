module

public import ParticleAdaptiveRecords
import RecordDomination
import BirthMartingale

/-! # G3.7 on the adaptive records

Domination applies to the predictable survivor law after the fresh deletion order.
The comparison uses a deterministic test for every possible selected schedule.
Iteration bounds the expectation under the original row law. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set ProbabilityTheory
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

private theorem integrable_initial_test (M : Model d) (n : ℕ) (i : Label n) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω : Noise M.toSamplerData n => f (ω.1 i)) (runLaw M.toSamplerData n) :=
  .of_bound (hf.comp (measurePreserving_initial_label M.toSamplerData n i).measurable).aestronglyMeasurable
    C (ae_of_all _ fun ω => hb (ω.1 i))

theorem integrable_birth_test (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω => f (S.birth n ω (k+1))) (runLaw M.toSamplerData n) :=
  .of_bound (hf.comp (S.measurable_birth n (k+1))).aestronglyMeasurable C
    (ae_of_all _ fun _ => hb _)

theorem integrable_recordMean (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω => S.recordMean n ω k f) (runLaw M.toSamplerData n) := by
  induction k with
  | zero =>
    simpa [recordMean, liveMean, live] using
      (integrable_finsetSum Finset.univ fun i _ => integrable_initial_test M n i hf hb).div_const (n+2 : ℝ)
  | succ k ih =>
    simp only [recordMean_succ]
    exact ih.add ((S.integrable_birth_test n k hf hb).div_const _)

/-- The expected initial record mean is exactly the prior integral. -/
theorem integral_recordMean_zero (n : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, S.recordMean n ω 0 f ∂runLaw M.toSamplerData n) = ∫ x, f x ∂M.prior := by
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
theorem survivorRefreshMean_div_le_record {H : ℝ} (A : S.Envelope H)
    (n k : ℕ) (hk : k ≤ completed n H) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    survivorRefreshMean M (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.live n ω k) (ω.2 k).1 f / population n ≤
      S.recordMean n ω k (A.op f) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let E := A.op f
  obtain ⟨_, hpE, _⟩ := A.properties hf hp hb
  let X := S.live n ω k
  let i := victim D X (ω.2 k).1
  have hsum : (∑ j : Fin (n+1), refreshProduct M (S.select n k X (ω.2 k).1).moves (M.mass (X i)) f (X (i.succAbove j))) ≤
      ∑ j : Label n, E (X j) := by
    calc
      _ ≤ ∑ j : Fin (n+1), E (X (i.succAbove j)) :=
        Finset.sum_le_sum fun _ _ => A.dominates hk X (ω.2 k).1 _ hf hp hb _
      _ ≤ _ := by
        rw [Fin.sum_univ_succAbove (fun j => E (X j)) i]
        exact le_add_of_nonneg_left (hpE (X i))
  have hpop : 0 ≤ population n := by unfold population; positivity
  have hlive : S.liveMean n ω k E ≤ S.recordMean n ω k E := by
    rw [recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hpE _) hpop)
  change (∑ j : Fin (n+1), refreshProduct M (S.select n k X (ω.2 k).1).moves (M.mass (X i)) f (X (i.succAbove j))) /
    (n+1 : ℝ) / population n ≤ _
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hsum hpop).trans hlive) (by positivity)

/-- Averaging over the row, the next birth divided by the population is bounded by
the expected historical envelope mean divided by the survivor count. -/
private theorem integral_birth_div_le_record {H : ℝ} (A : S.Envelope H)
    (n k : ℕ) (hk : k ≤ completed n H) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, f (S.birth n ω (k+1)) / population n ∂runLaw M.toSamplerData n) ≤
      (∫ ω, S.recordMean n ω k (A.op f) ∂runLaw M.toSamplerData n) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let P (ω : Noise D n) := survivorRefreshMean M (S.select n k (S.live n ω k) (ω.2 k).1).moves (S.live n ω k) (ω.2 k).1 f
  obtain ⟨hE, _, hbE, _⟩ := A.properties hf hp hb
  have hP : Integrable P (runLaw D n) :=
    integrable_condExp.congr (S.condExp_birth n k f hf ⟨C, hb⟩)
  have heq : (∫ ω, f (S.birth n ω (k+1)) ∂runLaw D n) = ∫ ω, P ω ∂runLaw D n := by
    exact (integral_condExp ((deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _))).symm.trans
      (integral_congr_ae (S.condExp_birth n k f hf ⟨C, hb⟩))
  rw [integral_div, heq, ← integral_div, ← integral_div]
  apply integral_mono (hP.div_const _) ((S.integrable_recordMean n k hE hbE).div_const _)
  intro ω
  exact S.survivorRefreshMean_div_le_record A n k hk ω hf hp hb

/-- For bounded nonnegative Borel tests, every completed birth adds at most a factor
1 + L/(N−1) to the record mean bound under the row's actual sampler law. -/
theorem integral_recordMean_le {H : ℝ} (A : S.Envelope H) (n k : ℕ)
    (hk : k ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, S.recordMean n ω k f ∂runLaw M.toSamplerData n) ≤
      (1 + A.L / (n+1)) ^ k * ∫ x, f x ∂M.prior := by
  induction k generalizing f C with
  | zero => simpa using (S.integral_recordMean_zero n hf hb).le
  | succ k ih =>
    obtain ⟨hE, hpE, hbE, hπE⟩ := A.properties hf hp hb
    have hI := (S.integrable_birth_test n k hf hb)
    simp only [recordMean_succ]
    rw [integral_add (S.integrable_recordMean n k hf hb) (hI.div_const _)]
    have hL := A.pos
    have hk' := (Nat.le_succ k).trans hk
    have hbirth := (S.integral_birth_div_le_record A n k (preBirth_le_completed hk) hf hp hb).trans
      (div_le_div_of_nonneg_right ((ih hk' hE hpE hbE).trans
        (mul_le_mul_of_nonneg_left hπE (by positivity))) (by positivity))
    apply (add_le_add (ih hk' hf hp hb) hbirth).trans_eq
    rw [pow_succ]
    ring


/-- Borel-set version of the mean record bound, counting every occurrence of each position. -/
theorem integral_recordMean_indicator_le {H : ℝ} (A : S.Envelope H) (n k : ℕ)
    (hk : k ≤ ⌈population n * H⌉₊) {s : Set (Point d)} (hs : MeasurableSet s) :
    (∫ ω, S.recordMean n ω k (s.indicator 1) ∂runLaw M.toSamplerData n) ≤
      (1 + A.L / (n+1)) ^ k * M.prior.real s := by
  have hb (x : Point d) : |s.indicator (1 : Point d → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [integral_indicator_one hs] using S.integral_recordMean_le A n k hk (measurable_one.indicator hs)
    (Set.indicator_nonneg (fun x _ => zero_le_one)) hb

/-- The row-dependent mean growth factor through the ceiling of N H. -/
theorem recordGrowth_le_horizon (n k : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {A : ℝ} (hA : 0 ≤ A) :
    (1 + A / (n+1)) ^ k ≤ Real.exp (A * (2*H+1)) := by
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
theorem integral_recordMean_le_horizon {H : ℝ} (A : S.Envelope H) (n k : ℕ) (hH : 0 ≤ H)
    (hk : k ≤ ⌈population n * H⌉₊) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, S.recordMean n ω k f ∂runLaw M.toSamplerData n) ≤
      Real.exp (A.L * (2*H+1)) * ∫ x, f x ∂M.prior := by
  exact (S.integral_recordMean_le A n k hk hf hp hb).trans
    (mul_le_mul_of_nonneg_right (recordGrowth_le_horizon n k hH hk A.pos.le) (integral_nonneg hp))

end ParticleReview.AdaptiveRule
