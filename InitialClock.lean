module

public import InitialCutoff
public import Mathlib.Probability.Distributions.Exponential
public import Mathlib.Probability.HasLaw

/-! # Current and revealed log clocks before the first deletion -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- Before the first deletion, the negative logarithm of the maximum initial mass
has the exponential law of rate equal to the population size. -/
theorem hasLaw_currentClock_zero (M : Model d) (n : ℕ) :
    HasLaw (fun ω => -Real.log (currentMass M n ω 0))
      (expMeasure (population n)) (runLaw M.toSamplerData n) := by
  let X := fun ω => currentMass M n ω 0
  have hX : Measurable X := measurable_currentMass_zero M n
  have hclock : Measurable (fun ω => -Real.log (X ω)) := (Real.measurable_log.comp hX).neg
  have hunit := ae_currentMass_zero_mem_Ioc M n
  have hrate : 0 < population n := by unfold population; positivity
  have : IsProbabilityMeasure (expMeasure (population n)) := isProbabilityMeasure_expMeasure hrate
  refine ⟨hclock.aemeasurable, Measure.eq_of_cdf _ _ (StieltjesFunction.ext fun t => ?_)⟩
  rw [cdf_expMeasure_eq hrate, cdf_eq_real, map_measureReal_apply hclock measurableSet_Iic]
  split_ifs with ht
  · have hcut : Real.exp (-t) ∈ Icc 0 1 :=
      ⟨(Real.exp_pos _).le, Real.exp_le_one_iff.mpr (neg_nonpos.mpr ht)⟩
    have hevent : (fun ω => -Real.log (X ω)) ⁻¹' Iic t =ᵐ[runLaw M.toSamplerData n]
        {ω | X ω < Real.exp (-t)}ᶜ := by
      filter_upwards [hunit] with ω hω
      apply propext
      change -Real.log (X ω) ≤ t ↔ ¬ X ω < Real.exp (-t)
      rw [not_lt, ← Real.le_log_iff_exp_le hω.1]
      exact neg_le
    rw [measureReal_congr hevent, probReal_compl_eq_one_sub (measurableSet_lt hX measurable_const),
      runLaw_real_currentMass_zero_lt M n hcut, ← Real.exp_nat_mul]
    simp [population]
  · have hempty : (fun ω => -Real.log (X ω)) ⁻¹' Iic t =ᵐ[runLaw M.toSamplerData n] ∅ := by
      filter_upwards [hunit] with ω hω
      apply propext
      change (-Real.log (X ω) ≤ t) ↔ False
      exact iff_false_intro fun h => ht ((neg_nonneg.mpr (Real.log_nonpos hω.1.le hω.2)).trans h)
    rw [measureReal_congr hempty, measureReal_empty]

/-- At event zero the revealed threshold is one for every realization. -/
@[simp] theorem revealedMass_zero (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    revealedMass M n ω 0 = 1 := by simp [revealedMass]

/-- At event zero the revealed clock is zero for every realization. -/
@[simp] theorem revealedClock_zero (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) :
    -Real.log (revealedMass M n ω 0) = 0 := by simp

end NestedSampling
