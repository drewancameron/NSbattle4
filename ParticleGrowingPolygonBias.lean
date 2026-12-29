module

public import ParticleGrowingPolygonScale
public import ParticleGrowingRecordPath

/-! # Original-scale limits for growing batches

Apply G5.69 to the polygon of historical means. The same two-time
covariance holds under both deterministic centering conventions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d a : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

namespace Wide

/-- Discrete centering, including the fractional batch at the terminal time. -/
theorem recordAt_discrete_bias_covariance (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : RootBound K)
    (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - centerAt M (K n) t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => recordAt S (K n) ω s (f i))
        (fun ω => recordAt S (K n) ω t (f j)) (runLaw M (K n)) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) := by
  obtain ⟨Q,hQ,hL⟩ := fixedRecordPath_clt S hrev K hw hH f hf bf
  exact recordAt_bias_covariance_of_moments S K f Q
    (recordPathMoments S hrev K hw.fraction_tendsto hH f hf bf Q hQ hL)

end Wide

theorem recordAt_discrete_bias_covariance (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - centerAt M (K n) t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => recordAt S (K n) ω s (f i))
        (fun ω => recordAt S (K n) ω t (f j)) (runLaw M (K n)) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) :=
  Wide.recordAt_discrete_bias_covariance S hrev K (.of_tendsto hw) hH f hf bf

/-- Bias against the continuous fluid record and actual covariance,
uniformly over the closed time interval and the finite family of marks. -/
theorem recordAt_bias_covariance (hrev : S.Reversible) (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, recordAt S (K n) ω t (f i) ∂runLaw M (K n)) - fluidRecordMean M t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => recordAt S (K n) ω s (f i))
        (fun ω => recordAt S (K n) ω t (f j)) (runLaw M (K n)) -
        refreshXiCov M S.moves s (f i) t (f j)| < ε) := by
  obtain ⟨hb,hc⟩ := recordAt_discrete_bias_covariance S hrev K hw hH f hf bf
  exact ⟨recordAt_fluid_bias_of_centerAt S K hw f hf bf hb,hc⟩

end ParticleReview.Growing
