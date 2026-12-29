module

public import ParticleUncappedCopyExact
import Mathlib.Analysis.SpecialFunctions.Complex.LogBounds

/-! # M2. Simultaneous rarity and population limits for a pure-copy schedule

This schedule copies the whole particle. Its permanent miss probability
equals the probability of an empty initial cut. The threshold is fixed
within each row and may change arbitrarily between rows. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview

theorem absence_power_limit {a : ℕ → ℝ} {l : ℝ}
    (ha : Tendsto (fun n => population n * a n) atTop (𝓝 l)) :
    Tendsto (fun n => (1 - a n)^(n+2)) atTop (𝓝 (Real.exp (-l))) := by
  have hu : Tendsto (fun k : ℕ => (k:ℝ) * -a (k-2)) atTop (𝓝 (-l)) := by
    rw [← tendsto_add_atTop_iff_nat 2]
    simpa [population] using ha.neg
  simpa [Function.comp_def,sub_eq_add_neg] using
    (Real.tendsto_one_add_pow_exp_of_tendsto hu).comp (tendsto_add_atTop_nat 2)

theorem absence_power_vanish {a : ℕ → ℝ} (hle : ∀ n, a n ≤ 1)
    (ha : Tendsto (fun n => population n * a n) atTop atTop) :
    Tendsto (fun n => (1 - a n)^(n+2)) atTop (𝓝 0) := by
  refine squeeze_zero (fun n => pow_nonneg (sub_nonneg.mpr (hle n)) _) ?_
    (Real.tendsto_exp_atBot.comp (tendsto_neg_atTop_atBot.comp ha))
  intro n
  have h : 1 - a n ≤ Real.exp (-a n) := by
    simpa [sub_eq_add_neg, add_comm] using Real.add_one_le_exp (-a n)
  refine (pow_le_pow_left₀ (sub_nonneg.mpr (hle n)) h (n+2)).trans_eq ?_
  simp [← Real.exp_nat_mul, population]

variable {d : ℕ} (M : Model d) {b : ℕ → ℝ}

/-- A finite limit for the expected initial count gives the exact limiting
probability of never clearing, including limit one at zero expected count. -/
theorem pureCopy_miss_limit (hb : ∀ n, 0 ≤ b n) {l : ℝ}
    (hl : Tendsto (fun n => population n * r (b n)) atTop (𝓝 l)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r (b n)})
      atTop (𝓝 (Real.exp (-l))) :=
  (absence_power_limit hl).congr fun n => (pureCopy_miss_exact M n (hb n)).symm

/-- With diverging expected initial count the permanent miss probability
vanishes. This conclusion places no bound on the number of events. -/
theorem pureCopy_miss_vanish (hb : ∀ n, 0 ≤ b n)
    (hl : Tendsto (fun n => population n * r (b n)) atTop atTop) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ¬ ∃ j, (pureCopy M).currentMass n ω j < r (b n)})
      atTop (𝓝 0) :=
  (absence_power_vanish (fun n => Real.exp_le_one_iff.mpr (neg_nonpos.mpr (hb n))) hl).congr
    fun n => (pureCopy_miss_exact M n (hb n)).symm

end ParticleReview
