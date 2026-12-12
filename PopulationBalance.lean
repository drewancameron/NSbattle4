module

public import Challenge

/-! # Pathwise balance for the labelled live population -/

@[expose] public section

noncomputable section
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- Only the victim label changes at event k+1. Each survivor contributes once on both sides. -/
theorem liveSum_succ_sub (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ)
    (f : Point d → ℝ) :
    (∑ j, f (live D n ω (k+1) j)) - (∑ j, f (live D n ω k j)) =
      f (birth D n ω (k+1)) - f (deleted D n ω (k+1)) := by
  classical
  let X := live D n ω k
  let i := victim D X (ω.2 k).1
  let b := eventBirth D X (ω.2 k) i
  change (∑ j, (f ∘ Function.update X i b) j) - (∑ j, (f ∘ X) j) = f b - f (X i)
  rw [Function.comp_update, Finset.sum_update_of_mem (Finset.mem_univ i),
    Finset.sdiff_singleton_eq_erase]
  rw [← Finset.sum_erase_add Finset.univ (f ∘ X) (Finset.mem_univ i)]
  simp only [Function.comp_apply]
  ring

/-- The change in the empirical live mean is the birth minus deletion, divided by N. -/
theorem population_mul_liveMean_succ_sub (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ)
    (f : Point d → ℝ) :
    population n * (liveMean D n ω (k+1) f - liveMean D n ω k f) =
      f (birth D n ω (k+1)) - f (deleted D n ω (k+1)) := by
  rw [liveMean, liveMean, ← sub_div, population, mul_div_cancel₀ _ (by positivity)]
  exact liveSum_succ_sub D n ω k f

/-- Initial particles and all births through event k consist of the live and deleted records,
with each occurrence counted at its own label or event. -/
theorem liveSum_add_deletedSum (D : SamplerData d) (n : ℕ) (ω : Noise D n) (k : ℕ)
    (f : Point d → ℝ) :
    (∑ i, f (live D n ω k i)) + ∑ j ∈ Finset.range k, f (deleted D n ω (j+1)) =
      (∑ i, f (ω.1 i)) + ∑ j ∈ Finset.range k, f (birth D n ω (j+1)) := by
  induction k with
  | zero => simp [live]
  | succ k ih =>
    simp only [Finset.sum_range_succ]
    linarith [liveSum_succ_sub D n ω k f]

/-- The historical record functional splits exactly into the current live mean and the
sum over completed deletions, each carrying weight 1/N. -/
theorem recordMean_eq_liveMean_add_deleted (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (f : Point d → ℝ) :
    recordMean M n ω k f = liveMean M.toSamplerData n ω k f +
      (∑ j ∈ Finset.range k, f (deleted M.toSamplerData n ω (j+1))) / population n := by
  unfold recordMean liveMean population
  rw [← add_div, ← add_div]
  exact congrArg (· / (n + 2 : ℝ)) (liveSum_add_deletedSum M.toSamplerData n ω k f).symm

end NestedSampling
