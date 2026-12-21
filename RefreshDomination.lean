module

public import RefreshBirth
public import RefreshRecords
public import RefreshEnvelope
import RecordDomination
import BirthMartingale

/-! # Expected historical record bounds for ordered schedules

The deterministic comparison keeps each surviving label and uses the whole
uncensored envelope. Only prior invariance of each factor is used to compute
its expectation. No assumption on level sets of the moves is needed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set ProbabilityTheory
namespace NestedSampling.RefreshSchedule
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem recordMean_succ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) :
    S.recordMean n ω (k+1) f =
      S.recordMean n ω k f + f (S.birth n ω (k+1)) / population n := by
  simp only [recordMean, Finset.sum_range_succ, add_div, add_assoc]

private theorem integrable_initial_test (M : Model d) (n : ℕ) (i : Label n) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω : Noise M.toSamplerData n => f (ω.1 i)) (runLaw M.toSamplerData n) :=
  .of_bound (hf.comp (measurePreserving_initial_label M.toSamplerData n i).measurable).aestronglyMeasurable
    C (ae_of_all _ fun ω => hb (ω.1 i))

theorem integrable_recordMean (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    Integrable (fun ω => S.recordMean n ω k f) (runLaw M.toSamplerData n) := by
  induction k with
  | zero =>
    simpa [recordMean, liveMean, live] using
      (integrable_finsetSum Finset.univ fun i _ => integrable_initial_test M n i hf hb).div_const (n+2 : ℝ)
  | succ k ih =>
    simp only [recordMean_succ]
    exact ih.add ((S.borelBirthLaw n k f hf ⟨C, hb⟩).2.1.div_const _)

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
theorem survivorRefreshMean_div_le_record (n k : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f / population n ≤
      S.recordMean n ω k (refreshEnvelope S.moves f) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let E := refreshEnvelope S.moves f
  obtain ⟨_, hpE, _⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hp hb
  let X := S.live n ω k
  let i := victim D X (ω.2 k).1
  have hsum : (∑ j : Fin (n+1), refreshProduct M S.moves (M.mass (X i)) f (X (i.succAbove j))) ≤
      ∑ j : Label n, E (X j) := by
    calc
      _ ≤ ∑ j : Fin (n+1), E (X (i.succAbove j)) :=
        Finset.sum_le_sum fun _ _ => (refreshProduct_le_envelope M S.moves S.markov_moves _ hf hp hb).2 _
      _ ≤ _ := by
        rw [Fin.sum_univ_succAbove (fun j => E (X j)) i]
        exact le_add_of_nonneg_left (hpE (X i))
  have hpop : 0 ≤ population n := by unfold population; positivity
  have hlive : S.liveMean n ω k E ≤ S.recordMean n ω k E := by
    rw [recordMean_eq_liveMean_add_deleted]
    exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hpE _) hpop)
  change (∑ j : Fin (n+1), refreshProduct M S.moves (M.mass (X i)) f (X (i.succAbove j))) /
    (n+1 : ℝ) / population n ≤ _
  rw [div_div, mul_comm, ← div_div]
  exact div_le_div_of_nonneg_right ((div_le_div_of_nonneg_right hsum hpop).trans hlive) (by positivity)

/-- Averaging over the row, the next birth divided by the population is bounded by
the expected historical envelope mean divided by the survivor count. -/
private theorem integral_birth_div_le_record (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, f (S.birth n ω (k+1)) / population n ∂runLaw M.toSamplerData n) ≤
      (∫ ω, S.recordMean n ω k (refreshEnvelope S.moves f) ∂runLaw M.toSamplerData n) / (n+1 : ℝ) := by
  let D := M.toSamplerData
  let E := refreshEnvelope S.moves f
  let P (ω : Noise D n) := survivorRefreshMean M S.moves (S.live n ω k) (ω.2 k).1 f
  obtain ⟨hE, _, hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hp hb
  have hP : Integrable P (runLaw D n) :=
    integrable_condExp.congr (S.condExp_birth n k f hf ⟨C, hb⟩)
  have heq : (∫ ω, f (S.birth n ω (k+1)) ∂runLaw D n) = ∫ ω, P ω ∂runLaw D n := by
    exact (integral_condExp ((deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _))).symm.trans
      (integral_congr_ae (S.condExp_birth n k f hf ⟨C, hb⟩))
  rw [integral_div, heq, ← integral_div, ← integral_div]
  apply integral_mono (hP.div_const _) ((S.integrable_recordMean n k hE hbE).div_const _)
  intro ω
  exact S.survivorRefreshMean_div_le_record n k ω hf hp hb

/-- For bounded nonnegative Borel tests, every completed birth adds at most a factor
1 + 2^T/(N−1) to the record mean bound under the row's actual sampler law. -/
theorem integral_recordMean_le (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hp : 0 ≤ f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    (∫ ω, S.recordMean n ω k f ∂runLaw M.toSamplerData n) ≤
      (1 + (2 : ℝ) ^ M.T / (n+1)) ^ k * ∫ x, f x ∂M.prior := by
  induction k generalizing f C with
  | zero => simpa using (S.integral_recordMean_zero n hf hb).le
  | succ k ih =>
    let E := refreshEnvelope S.moves f
    obtain ⟨hE, hpE, hbE⟩ := refreshEnvelope_properties S.moves S.markov_moves hf hp hb
    have hI := (S.borelBirthLaw n k f hf ⟨C, hb⟩).2.1
    simp only [recordMean_succ]
    rw [integral_add (S.integrable_recordMean n k hf hb) (hI.div_const _)]
    have hbirth := (S.integral_birth_div_le_record n k hf hp hb).trans
      (div_le_div_of_nonneg_right (ih hE hpE hbE) (by positivity))
    rw [integral_refreshEnvelope M S.moves S.markov_moves hπ hf hp hb, S.length_moves] at hbirth
    apply (add_le_add (ih hf hp hb) hbirth).trans_eq
    rw [pow_succ]
    ring


/-- Borel-set version of the mean record bound, counting every occurrence of each position. -/
theorem integral_recordMean_indicator_le (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (n k : ℕ) {s : Set (Point d)} (hs : MeasurableSet s) :
    (∫ ω, S.recordMean n ω k (s.indicator 1) ∂runLaw M.toSamplerData n) ≤
      (1 + (2 : ℝ) ^ M.T / (n+1)) ^ k * M.prior.real s := by
  have hb (x : Point d) : |s.indicator (1 : Point d → ℝ) x| ≤ 1 := by
    by_cases hx : x ∈ s <;> simp [hx]
  simpa only [integral_indicator_one hs] using S.integral_recordMean_le hπ n k (measurable_one.indicator hs)
    (Set.indicator_nonneg (fun x _ => zero_le_one)) hb

theorem recordMean_nonneg (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {f : Point d → ℝ} (hn : 0 ≤ f) : 0 ≤ S.recordMean n ω k f :=
  add_nonneg (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by positivity))
    (div_nonneg (Finset.sum_nonneg fun _ _ => hn _) (by unfold population; positivity))

/-- G5.47 for each finite event, including the endpoint a=0. -/
theorem runLaw_real_currentMass_le_growth (hπR : ∀ R ∈ S.moves, R.Invariant M.prior) (n k : ℕ)
    {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | S.currentMass n ω k ≤ a} ≤
      (1 + (2 : ℝ)^M.T / (n+1))^k * a := by
  let s := M.mass ⁻¹' Iic a
  have hs : MeasurableSet s := M.measurable_mass measurableSet_Iic
  have hπ : M.prior.real s = a := by
    change M.prior.real (M.mass ⁻¹' Iic a) = _
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Iic, M.map_mass,
      ← measureReal_congr Iio_ae_eq_Iic, measureReal_def, Measure.restrict_apply measurableSet_Iio,
      Iio_inter_Ioo, min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]
  let f := s.indicator (1 : Point d → ℝ)
  have hf : Measurable f := measurable_one.indicator hs
  have hn : 0 ≤ f := indicator_nonneg fun _ _ => zero_le_one
  have hb (x) : |f x| ≤ 1 := by by_cases hx : x ∈ s <;> simp [f,hx]
  have h := mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => S.recordMean_nonneg n ω k hn)
    (S.integrable_recordMean n k hf hb) 1
  rw [one_mul] at h
  have hmean := S.integral_recordMean_indicator_le hπR n k hs
  rw [hπ] at hmean
  apply le_trans _ (h.trans hmean)
  refine measureReal_mono ?_
  intro ω hω
  change 1 ≤ S.recordMean n ω k f
  rw [S.recordMean_eq_liveMean_add_deleted]
  have hl : S.liveMean n ω k f = 1 := by
    have he (i : Label n) : f (S.live n ω k i) = 1 :=
      indicator_of_mem (show S.live n ω k i ∈ s from
        (S.mass_live_le_currentMass n ω k i).trans hω) _
    simp [liveMean,he,Label]
    positivity
  rw [hl]
  exact le_add_of_nonneg_right (div_nonneg (Finset.sum_nonneg fun _ _ => hn _)
    (by unfold population; positivity))

/-- At every event, a nonpositive current cutoff would put at least one unit
of the historical record in a prior-null closed cut. -/
theorem ae_currentMass_pos_of_record (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ k, 0 < S.currentMass n ω k := by
  refine ae_all_iff.mpr fun k => ?_
  have h := S.runLaw_real_currentMass_le_growth hπ n k (a := 0) (by simp)
  rw [mul_zero] at h
  rw [ae_iff]
  simpa [not_lt, ← measureReal_eq_zero_iff] using le_antisymm h measureReal_nonneg

/-- Both clocks have positive mass inputs simultaneously, including the
initial revealed mass and all finite indices of the uncapped run. -/
theorem positiveCutoffs (hπ : ∀ R ∈ S.moves, R.Invariant M.prior) : S.PositiveCutoffs := by
  intro n
  filter_upwards [S.ae_currentMass_pos_of_record hπ n] with ω hω
  intro k
  refine ⟨hω k, ?_⟩
  cases k with
  | zero => simp [revealedMass]
  | succ k =>
    rw [S.revealedMass_succ n ω k]
    exact hω k

end NestedSampling.RefreshSchedule
