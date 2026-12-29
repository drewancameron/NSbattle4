module

public import ParticleScheduledRule
public import ParticleAdaptiveClockComparison
public import RefreshConclusion

/-! # G5.44 and G5.47–51 on both physical clocks of an ordered schedule

The unit cut uses the historical record including its fractional birth. The
current maximum and the revealed value only use completed events. The bound
on the Taylor error is uniform in both conventions and holds on every row.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M)
    (hrev : S.Reversible) (F : RefreshTests M S.moves m l) {H : ℝ}

namespace AdaptiveRule

theorem fixed_unitCutValue (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    (fixed S).unitCutValue n ω t = S.fluctuation F n ω t (.cut F.oneIndex) := by
  simp only [unitCutValue,fixed_centeredRecord,RefreshSchedule.centeredRecord,
    RefreshSchedule.fluctuation,RefreshSchedule.observation,RefreshSchedule.centre,
    F.one_eq,fluidRecordMean_cutTest]

theorem fixed_scaledMass (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    (fixed S).scaledMass h n ω t = S.fluctuation F n ω t (massCoord h) := by
  cases h <;> simp only [scaledMass,cutoffAt,fixed_currentMass,fixed_revealedMass,
    RefreshSchedule.fluctuation,massCoord,RefreshSchedule.observation,RefreshSchedule.centre]

theorem fixed_scaledLogClock (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    (fixed S).scaledLogClock h n ω t = S.fluctuation F n ω t (clockCoord h) := by
  cases h <;> simp only [scaledLogClock,cutoffAt,fixed_currentMass,fixed_revealedMass,
    RefreshSchedule.fluctuation,clockCoord,RefreshSchedule.observation,RefreshSchedule.centre]

theorem fixed_logTaylorError (h : CutoffKind) :
    (fixed S).logTaylorError h = S.clockError F h := by
  funext n ω t
  rw [logTaylorError,fixed_scaledLogClock S F,fixed_scaledMass S F]
  rfl

end AdaptiveRule

open AdaptiveRule
include hrev

/-- G5.44 with the supremum inside the row norm. The current and revealed
coordinates have the same random leading term on the original row. -/
theorem scheduled_mass_comparison (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (fun n ω t =>
      S.fluctuation F n ω t (massCoord h) + r t * S.fluctuation F n ω t (.cut F.oneIndex)) := by
  have he : (fixed S).massResidual h = fun n ω t =>
      S.fluctuation F n ω t (massCoord h) + r t * S.fluctuation F n ω t (.cut F.oneIndex) := by
    funext n ω t
    rw [massResidual,fixed_scaledMass S F,fixed_unitCutValue S F]
  rw [← he]
  exact (fixed S).massComparison_of_selects (fixedEnvelope S hrev H) (fixed_selects S hrev H) hH h

/-- G5.51 on the original, untruncated clocks. In particular the offset at
zero is still present in the current clock. -/
theorem scheduled_clock_comparison (hH : 0 ≤ H) (h : CutoffKind) :
    UniformRowL2 M H (fun n ω t =>
      S.fluctuation F n ω t (clockCoord h) - S.fluctuation F n ω t (.cut F.oneIndex)) := by
  have he : (fixed S).clockResidual h = fun n ω t =>
      S.fluctuation F n ω t (clockCoord h) - S.fluctuation F n ω t (.cut F.oneIndex) := by
    funext n ω t
    rw [clockResidual,fixed_scaledLogClock S F,fixed_unitCutValue S F]
  rw [← he]
  exact (fixed S).logClockComparison_of_selects (fixedEnvelope S hrev H)
    (fixed_selects S hrev H) hH h

theorem scheduled_mass (hH : 0 ≤ H) (h : CutoffKind) :
    VanishesInL2 M H (fun n ω t =>
      S.fluctuation F n ω t (massCoord h) + r t * S.fluctuation F n ω t (.cut F.oneIndex)) :=
  (scheduled_mass_comparison S hrev F hH h).vanishesInL2

theorem scheduled_clock (hH : 0 ≤ H) (h : CutoffKind) :
    VanishesInL2 M H (fun n ω t =>
      S.fluctuation F n ω t (clockCoord h) - S.fluctuation F n ω t (.cut F.oneIndex)) :=
  (scheduled_clock_comparison S hrev F hH h).vanishesInL2

/-- The constant works for both physical conventions. Any fixed positive
integer moment order is allowed, including odd orders. -/
theorem scheduled_taylor_moment (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (h : CutoffKind) n,
      MemLp (supError H (S.clockError F h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (S.clockError F h n)) p (runLaw M.toSamplerData n) ≤
        B / Real.sqrt (population n) := by
  simpa only [fixed_logTaylorError S F] using
    (fixed S).logTaylor_moment_of_selects (fixedEnvelope S hrev H) (fixed_selects S hrev H) hH p hp

/-- The exact integral and real-root formulation of the Taylor companion. -/
theorem scheduled_taylor (hH : 0 ≤ H) (h : CutoffKind) (k : ℕ) (hk : 0 < k) :
    (∀ n, Integrable (fun ω => supError H (S.clockError F h n) ω ^ (2*k))
      (runLaw M.toSamplerData n)) ∧
    ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      errorNorm (runLaw M.toSamplerData n) H (2*k) (S.clockError F h n) ≤
        C / Real.sqrt (population n) := by
  let p := 2*k
  have hp : 0 < p := by dsimp [p]; omega
  obtain ⟨C,hC,hb⟩ := scheduled_taylor_moment S hrev F hH p hp
  have he (n ω) : ‖supError H (S.clockError F h n) ω‖ = supError H (S.clockError F h n) ω :=
    Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)
  refine ⟨fun n => ?_, C,hC,Eventually.of_forall fun n => ?_⟩
  · simpa only [he,p] using (hb h n).1.integrable_norm_pow hp.ne'
  · have hl := (hb h n).2
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp)
      (hb h n).1.aestronglyMeasurable] at hl
    change errorNorm (runLaw M.toSamplerData n) H p (S.clockError F h n) ≤ _
    simpa only [errorNorm,ENNReal.toReal_natCast,Real.rpow_natCast,he] using hl

end ParticleReview
