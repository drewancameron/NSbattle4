module

public import ParticleFloorClock
public import ParticleFloorRaw
public import ParticleAdaptiveClockComparison
public import ParticleAdaptiveRawRows
public import ParticleAdaptiveRawCutoffs
import all ParticleFloorClock
import ClockTaylorBound

/-! # The Taylor rate for both raw rules (G5.48–51)

For the survivor-fitted rule the cubic envelope uses the raw cutoff moments
and the terminal logarithm on the actual run, and the pointwise Taylor
inequality on the probability-one set of positive cutoffs. No activation
probability enters. The oracle agrees with its bounded reference through
the fractional birth on every outcome, so both conventions inherit the
reference estimate. The constant works for both conventions from the first
row, at every positive integer order.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
namespace ParticleReview
variable {d : ℕ} {κ H : ℝ}

namespace AdaptiveRule
variable {M : Model d} (S : AdaptiveRule M)

/-- G5.48–50 on one stream. A positive terminal current mass suffices for both
conventions at every time on the closed horizon, including zero and H. -/
theorem logTaylorError_le_of_pos (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (hpos : 0 < S.currentMass n ω (completed n H)) {t : ℝ} (ht : t ∈ Icc 0 H) :
    |S.logTaylorError h n ω t| ≤ S.clockTaylorBound n H ω := by
  have hq : S.cutoffAt h n ω t = S.currentMass n ω (completed n t) ∨
      S.cutoffAt h n ω t = S.revealedMass n ω (completed n t) := by
    cases h <;> simp [cutoffAt]
  have hl := S.terminal_currentMass_le n ω ht hq
  have hy := neg_nonneg.mpr (log_nonpos hpos.le (S.currentMass_bounds n ω (completed n H)).2)
  have he := scaled_clock_taylor_le ht (by unfold population; positivity : 0 < population n)
    (hpos.trans_le hl) hy (neg_le_neg (log_le_log hpos hl))
    (S.scaled_physicalMass_sub_r_le n ω ht hq)
  exact he.trans_eq (by rw [clockTaylorBound,one_div,div_eq_mul_inv,mul_comm])

/-- The supremum is dominated on the same stream. -/
theorem supError_logTaylorError_le_of_pos (hH : 0 ≤ H) (h : CutoffKind) (n : ℕ)
    (ω : Noise M.toSamplerData n) (hpos : 0 < S.currentMass n ω (completed n H)) :
    supError H (S.logTaylorError h n) ω ≤ S.clockTaylorBound n H ω := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  exact ciSup_le fun t : ClockInterval H => S.logTaylorError_le_of_pos h n ω hpos t.2

/-- Agreement through the fractional birth fixes both cutoffs on the closed
horizon, hence the whole Taylor error path. -/
theorem PrefixAgreement.supError_logTaylorError {A B : AdaptiveRule M} {n : ℕ}
    {ω : Noise M.toSamplerData n} (hag : A.PrefixAgreement B ω (completed n H))
    (h : CutoffKind) :
    supError H (A.logTaylorError h n) ω = supError H (B.logTaylorError h n) ω := by
  unfold supError
  congr 1
  funext t
  simp only [logTaylorError,scaledLogClock,scaledMass,hag.cutoffAt h t t.2]

end AdaptiveRule

open AdaptiveRule

/-- The cubic envelope on the survivor-fitted run, with the rate at every
positive integer order from the first row. -/
theorem raw_clockTaylorBound_moment (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      MemLp ((rawRule M κ).clockTaylorBound n H) p (runLaw M.toSamplerData n) ∧
      lpNorm ((rawRule M κ).clockTaylorBound n H) p (runLaw M.toSamplerData n) ≤
        C / sqrt (population n) :=
  raw_taylor_bound M κ hH (raw_cutoff_moments M hκ hH) p hp

/-- G5.51 for the survivor-fitted rule and for its deterministic oracle, each
on its own row law. One constant works for both cutoff conventions and all
rows, with no truncation of the logarithm. -/
theorem raw_logTaylor_moment (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    {A : AdaptiveRule M} (hS : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : CutoffKind) n,
      MemLp (supError H (A.logTaylorError h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (A.logTaylorError h n)) p (runLaw M.toSamplerData n) ≤
        B / sqrt (population n) := by
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  rcases hS with rfl | rfl
  · obtain ⟨B,hB,hb⟩ := raw_clockTaylorBound_moment M hκ hH p hp
    refine ⟨B,hB,fun h n => ?_⟩
    have hm := ((rawRule M κ).logTaylorError_sup h n hH).1.aestronglyMeasurable
      (μ := runLaw M.toSamplerData n)
    have hd : ∀ᵐ ω ∂runLaw M.toSamplerData n,
        ‖supError H ((rawRule M κ).logTaylorError h n) ω‖ ≤
          (rawRule M κ).clockTaylorBound n H ω := by
      filter_upwards [rawRule_positiveCutoffs M κ n] with ω hω
      rw [supError,Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
      exact (rawRule M κ).supError_logTaylorError_le_of_pos hH h n ω (hω (completed n H)).1
    exact ⟨(hb n).1.mono' hm hd,
      (ENNReal.toReal_mono (hb n).1.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hd)).trans (hb n).2⟩
  · obtain ⟨c,C,hband⟩ := rawBand_exists M hκ H
    obtain ⟨B,hB,hb⟩ := (oracleRule M c C κ).logTaylor_moment κ hband.pos hband.lt.le
      (.inr rfl) hH p hp
    refine ⟨B,hB,fun h n => ?_⟩
    have he : supError H ((rawOracleRule M κ).logTaylorError h n) =
        supError H ((oracleRule M c C κ).logTaylorError h n) :=
      funext fun ω => (hband.oracle_agreement hH ω).supError_logTaylorError h
    rw [he]
    exact hb h n

/-- The Taylor field of the adaptive target, with its integral and real-root
conventions. The bound holds from the first row. -/
theorem raw_logTaylor_error (M : Model d) (hκ : 0 < κ) (hH : 0 ≤ H)
    {A : AdaptiveRule M} (hS : A = rawRule M κ ∨ A = rawOracleRule M κ)
    (h : CutoffKind) (k : ℕ) (hk : 0 < k) :
    (∀ n, Integrable (fun ω => supError H (A.logTaylorError h n) ω ^ (2*k))
      (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (A.logTaylorError h n) ≤
        C / Real.sqrt (population n) := by
  let p := 2*k
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨C,hC,hb⟩ := raw_logTaylor_moment M hκ hH hS p hp
  have he (n ω) : ‖supError H (A.logTaylorError h n) ω‖ = supError H (A.logTaylorError h n) ω :=
    Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)
  refine ⟨fun n => ?_, C,hC,Eventually.of_forall fun n => ?_⟩
  · simpa only [he,p] using (hb h n).1.integrable_norm_pow hp.ne'
  · have hl := (hb h n).2
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      (hb h n).1.aestronglyMeasurable] at hl
    change errorNorm (runLaw M.toSamplerData n) H p (A.logTaylorError h n) ≤ _
    simpa only [errorNorm,ENNReal.toReal_natCast,Real.rpow_natCast,he] using hl

end ParticleReview
