module

public import ParticleBatchComparison
public import ParticleBatchPolygon
public import FixedPathProducts
public import InitialObservationCLT
import all CenteredClassDrift
import Mathlib.Topology.ContinuousMap.SecondCountableSpace

/-! # Centering the historical polygon at the continuous fluid record

On the logarithmic grid interpolate the uncentered record first, then
subtract the continuous center at the actual observation time. G2T.7
and G4.68 require control through the last partially used pair. The
change of center is deterministic, uniformly for bounded Borel marks. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Batch
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Both members of the next pair enter with the same fractional weight. -/
def recordAt (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  recordMean S n ω (completed n t) f + cellFraction n t *
    (recordMean S n ω (completed n t + 1) f - recordMean S n ω (completed n t) f)

def fluidPolygon (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  Real.sqrt (population (n+1)) * (recordAt S n ω t f - fluidRecordMean M t f)

theorem continuous_recordAt (n : ℕ) (ω : Noise M n) (f : Point d → ℝ) :
    Continuous (fun t : ClockInterval H => recordAt S n ω t f) := by
  let R j := recordMean S n ω j f
  have he (t : ClockInterval H) :
      recordAt S n ω t f = R 0 + ∑ j ∈ Finset.range (completed n H + 1),
        cellWeight n t j * (R (j+1) - R j) := by
    rw [sum_cellWeight n t.2.1 (Nat.lt_succ_of_le (completed_mono n t.2.2)),
      Finset.sum_range_sub R]
    unfold recordAt R
    ring
  simp_rw [he]
  unfold cellWeight
  fun_prop

theorem continuous_fluidPolygon (n : ℕ) (ω : Noise M n) {f : Point d → ℝ}
    (hf : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    Continuous (fun t : ClockInterval H => fluidPolygon S n ω t f) := by
  have hB := (abs_nonneg _).trans (hb 0)
  have hl : LipschitzWith ⟨B,hB⟩ (fun t : ClockInterval H => fluidRecordMean M t f) := by
    apply LipschitzWith.of_dist_le_mul
    have h (s t : ClockInterval H) (hst : (s:ℝ) ≤ t) :
        dist (fluidRecordMean M t f) (fluidRecordMean M s f) ≤ B * dist t s := by
      rw [Subtype.dist_eq, Real.dist_eq, Real.dist_eq, abs_of_nonneg (sub_nonneg.mpr hst)]
      exact abs_fluidRecordMean_time_sub_le M s.2.1 hst hf hb
    intro t s
    rcases le_total (s:ℝ) t with hst|hts
    · exact h s t hst
    · rw [dist_comm,dist_comm t]
      exact h t s hts
  exact ((continuous_recordAt S n ω f).sub hl.continuous).const_mul _

/-- The continuous centering need not be linear between grid points. -/
def fluidRecordPath (n : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) (ω : Noise M n) : C(ClockInterval H, ℝ) :=
  ⟨fun t => fluidPolygon S n ω t f, continuous_fluidPolygon S n ω hf bf.choose_spec⟩

theorem measurable_fluidRecordPath (n : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Measurable (fluidRecordPath S n (H := H) hf bf) := by
  apply ContinuousMap.measurable_iff_eval.mpr
  intro t
  have h j := measurable_recordMean S n j hf
  exact measurable_const.mul (((h _).add
    (measurable_const.mul ((h _).sub (h _)))).sub_const _)

theorem scaled_step_tendsto :
    Tendsto (fun n => Real.sqrt (population (n+1)) * step n) atTop (𝓝 0) := by
  have h := scaled_fraction_tendsto.div fraction_div_step_tendsto (by norm_num)
  rw [zero_div] at h
  refine h.congr (fun n => ?_)
  simp only [Pi.div_apply]
  field_simp [(step_pos n).ne', (fraction_pos n).ne']

/-- The empirical record cancels, leaving only the interpolated discrete
center minus the continuous center. -/
theorem fluidPolygon_sub_polygon (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) :
    let j := completed n t
    fluidPolygon S n ω t f - polygon S n ω t f = Real.sqrt (population (n+1)) *
      ((center M n j f - fluidRecordMean M (time n j) f) +
        (cellFraction n t * (fraction n * fluidLiveMean M (time n (j+1)) f) -
          (fluidRecordMean M t f - fluidRecordMean M (time n j) f))) := by
  intro j
  simp only [fluidPolygon,recordAt,polygon,centeredRecord,center_succ,j]
  ring

/-- Uniform over the whole closed horizon, every noise stream and every
Borel mark with the stated common bound. -/
theorem fluidPolygon_gap_uniform (H B : ℝ) {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ t ∈ Icc 0 H, ∀ ω, ∀ f : Point d → ℝ, Measurable f →
      (∀ x, |f x| ≤ B) → |fluidPolygon S n ω t f - polygon S n ω t f| < ε := by
  have hlim : Tendsto (fun n => Real.sqrt (population (n+1)) *
      (fraction n * B + B * step n)) atTop (𝓝 0) := by
    simpa [mul_add, mul_assoc, mul_comm, mul_left_comm] using
      ((scaled_fraction_tendsto.add scaled_step_tendsto).mul_const B)
  filter_upwards [scaled_center_gap_uniform M H B (half_pos hε),
    hlim.eventually_lt_const (half_pos hε)] with n hn he t ht ω f hf hb
  let j := completed n t
  have hB := (abs_nonneg _).trans (hb 0)
  have hl : time n j ≤ t := time_completed_le n ht.1
  have hj : time n j ≤ H + step n :=
    (hl.trans ht.2).trans (le_add_of_nonneg_right (step_pos n).le)
  have h₀ := hn j hj _ ⟨sequential_le_time n j, le_rfl⟩ f hf hb
  have hgap : t - time n j ≤ step n := by
    have h : t < time n (j+1) := lt_time_completed_succ n t
    rw [time_succ, ← sub_lt_iff_lt_add'] at h
    exact h.le
  have h₁ : |cellFraction n t * (fraction n * fluidLiveMean M (time n (j+1)) f)| ≤
      fraction n * B := by
    rw [abs_mul, abs_of_nonneg (cellFraction_mem n ht.1).1]
    refine (mul_le_of_le_one_left (abs_nonneg _) (cellFraction_mem n ht.1).2.le).trans ?_
    rw [abs_mul, abs_of_pos (fraction_pos n)]
    exact mul_le_mul_of_nonneg_left (abs_fluidLiveMean_le_bound M (time_nonneg n _) hb)
      (fraction_pos n).le
  have h₂ := (abs_fluidRecordMean_time_sub_le M (time_nonneg n j) hl hf hb).trans
    (mul_le_mul_of_nonneg_left hgap hB)
  rw [fluidPolygon_sub_polygon, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  refine lt_of_le_of_lt (mul_le_mul_of_nonneg_left
    ((abs_add_le ..).trans (add_le_add le_rfl ((abs_sub ..).trans (add_le_add h₁ h₂))))
      (Real.sqrt_nonneg _)) ?_
  rw [mul_add]
  exact (add_lt_add h₀ he).trans_eq (add_halves _)

theorem fluidRecordPath_gap_uniform (H : ℝ) (f : Fin a → Point d → ℝ)
    (hf : ∀ i, Measurable (f i)) (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B)
    {ε : ℝ} (hε : 0 < ε) :
    ∀ᶠ n in atTop, ∀ ω : Noise M n, ‖ContinuousMap.pi (fun i =>
      fluidRecordPath S n (H := H) (hf i) (bf i) ω) -
      ContinuousMap.pi (fun i => fixedRecordPath S n (H := H) (f i) ω)‖ < ε := by
  filter_upwards [eventually_all.mpr (fun i => fluidPolygon_gap_uniform S H
    (bf i).choose (half_pos hε))] with n hn ω
  refine lt_of_le_of_lt ((ContinuousMap.norm_le _ (half_pos hε).le).mpr ?_) (half_lt_self hε)
  intro t
  apply (pi_norm_le_iff_of_nonneg (half_pos hε).le).mpr
  intro i
  exact (hn i _ t.2 ω _ (hf i) (bf i).choose_spec).le

/-- The same continuous vector law holds with the true fluid record at t. -/
theorem fluidRecordPath_limit (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hQ : TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      fixedRecordPath S n (H := H) (f i) ω)) atTop id (runLaw M) Q.toMeasure) :
    TendstoInDistribution (fun n ω => ContinuousMap.pi (fun i =>
      fluidRecordPath S n (H := H) (hf i) (bf i) ω)) atTop id (runLaw M) Q.toMeasure := by
  let : ∀ n, MeasurableSpace (Noise M n) := fun n => inferInstance
  refine tendstoInDistribution_of_row_perturbation hQ
    (fun n => continuous_pi_fixedPaths.measurable.comp
      (Measurable.of_eval fun i => measurable_fluidRecordPath S n (hf i) (bf i)))
    (fun n => continuous_pi_fixedPaths.measurable.comp
      (Measurable.of_eval fun i => measurable_fixedRecordPath S n (hf i))) ?_
  intro ε hε
  apply tendsto_const_nhds.congr'
  filter_upwards [fluidRecordPath_gap_uniform S H f hf bf hε] with n hn
  symm
  exact measure_mono_null (fun ω hω => ((hn ω).not_ge hω).elim) measure_empty

end ParticleReview.Batch
