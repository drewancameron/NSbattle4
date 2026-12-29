module

public import ParticleBatchPolygonScale
public import ParticleBatchRecordPath

/-! # Original-scale limits for two simultaneous deaths

Apply G5.69 to the polygon of historical means. The same two-time
covariance holds under both deterministic centering conventions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview.Batch
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

/-- Discrete centering, including the fractional pair at the terminal time. -/
theorem recordAt_discrete_bias_covariance (hrev : S.Reversible) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population (n+1)) *
        |(∫ ω, recordAt S n ω t (f i) ∂runLaw M n) - centerAt M n t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population (n+1) * covariance (fun ω => recordAt S n ω s (f i))
        (fun ω => recordAt S n ω t (f j)) (runLaw M n) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) := by
  obtain ⟨Q,hQ,hL⟩ := fixedRecordPath_clt S hrev hH f hf bf
  exact recordAt_bias_covariance_of_moments S f Q (recordPathMoments S hrev hH f hf bf Q hQ hL)

/-- Bias against the continuous fluid record and actual covariance,
uniformly over the closed time interval and the finite family of marks. -/
theorem recordAt_bias_covariance (hrev : S.Reversible) (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population (n+1)) *
        |(∫ ω, recordAt S n ω t (f i) ∂runLaw M n) - fluidRecordMean M t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population (n+1) * covariance (fun ω => recordAt S n ω s (f i))
        (fun ω => recordAt S n ω t (f j)) (runLaw M n) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) := by
  obtain ⟨hb,hc⟩ := recordAt_discrete_bias_covariance S hrev hH f hf bf
  exact ⟨recordAt_fluid_bias_of_centerAt S f hf bf hb,hc⟩

end ParticleReview.Batch
