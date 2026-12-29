module

public import ParticleGrowingRecordComparison
public import ParticleGrowingFluidPath

/-! # Matching the raw polygons for one death per batch

The ordered sampler counts events at intervals 1/N. The growing-batch
construction at K = 1 uses intervals Δ = −log(1−1/N). Rescaling time
matches the fractional birth as well as every completed prefix. -/

@[expose] public section
noncomputable section
open NestedSampling
namespace ParticleReview.Growing
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem recordAt_single (n : ℕ) (ω : Noise M (0 : Width n)) (t : ℝ) (f : Point d → ℝ) :
    recordAt S (0 : Width n) ω t f =
      S.recordAt n (singleNoise M n ω) (t / step (0 : Width n) / population n) f := by
  have hN : population n ≠ 0 := by unfold population; positivity
  have ht : population n * (t / step (0 : Width n) / population n) =
      t / step (0 : Width n) := mul_div_cancel₀ _ hN
  rw [recordAt, recordMean_succ, add_sub_cancel_left, Finset.sum_eq_single
    (0 : Slot (0 : Width n))]
  · rw [birth_single, recordMean_single, cellFraction, RefreshSchedule.recordAt]
    simp only [completed, NestedSampling.completed, ht]
    split
    · rename_i h
      rw [h, zero_mul, add_zero]
    · rw [mul_div_assoc]
  · intro i _ hi
    exact (hi (Fin.eq_zero (i : Fin 1))).elim
  · simp

end ParticleReview.Growing
