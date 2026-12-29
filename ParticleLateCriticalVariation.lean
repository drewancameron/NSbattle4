module

public import ParticleLateCriticalRegion
import all ParticleLateVariation

/-! # Variation on a good event across two windows

Use a single discounted innovation maximum and a single width
correction. Only the integrated prediction cost is split at the
intermediate deterministic event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking.Small
variable {d : ℕ} {M : Model d}

theorem variation {S : RefreshSchedule M} {n j k K : ℕ}
    {E : Set (Noise M.toSamplerData n)} {f : Point d → ℝ} {A B D : ℝ}
    (bf : ∀ x, |f x| ≤ 1) (hjk : j ≤ k) (hk : k ≤ K)
    (h1 : L2Cap (runLaw M.toSamplerData n) (E.indicator (predictionCost S f n j k)) A)
    (h2 : L2Cap (runLaw M.toSamplerData n) (E.indicator (predictionCost S f n k K)) B)
    (h3 : L2Cap (runLaw M.toSamplerData n) (lateNoiseSup S f n j) D) :
    L2Cap (runLaw M.toSamplerData n) (E.indicator (lateGap S f n j K))
      (D + Real.sqrt (population n) * (A+B) + 2 / Real.sqrt (population n)) := by
  have hN : 0 < population n := by unfold population; positivity
  apply ((h3.add ((h1.add h2).mul (Real.sqrt_nonneg (population n)))).add
    (L2Cap.const _ (by positivity : 0 ≤ 2 / Real.sqrt (population n)))).upper
  intro ω
  have hn : 0 ≤ lateNoiseSup S f n j ω :=
    (abs_nonneg _).trans (le_lateNoiseSup S bf n j j ω)
  by_cases hω : ω ∈ E
  · rw [indicator_of_mem hω,indicator_of_mem hω,indicator_of_mem hω]
    have he : predictionCost S f n j k ω + predictionCost S f n k K ω =
        predictionCost S f n j K ω := Finset.sum_Ico_consecutive _ hjk hk
    rw [he]
    apply ciSup_le
    intro i
    split
    · next hi =>
      rw [gridTotal_late S f n ω hi.1]
      refine (abs_add_le ..).trans (add_le_add ((abs_add_le ..).trans
        (add_le_add (le_lateNoiseSup S bf n j i ω) (prediction_le S ω j hi.2)))
        ((abs_lateWidth_le S bf n ω hi.1).trans ?_))
      exact div_le_div_of_nonneg_right (by linarith [weight_one n j]) (Real.sqrt_nonneg _)
    · have h0 : 0 ≤ predictionCost S f n j K ω :=
        Finset.sum_nonneg fun _ _ => mul_nonneg (eventWeight_succ_pos ..).le (abs_nonneg _)
      positivity
  · rw [indicator_of_notMem hω,indicator_of_notMem hω,indicator_of_notMem hω]
    positivity

end ParticleReview.Shrinking.Small
