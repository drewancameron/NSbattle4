module

public import ParticleIntrinsicReentry
import Mathlib.MeasureTheory.Integral.Indicator

/-! # Truncation errors on a fixed finite row prefix

A fixed prefix uses only finitely many evaluations of the mark. Pointwise
convergence therefore suffices to control the maximum error in probability,
even for a row where the fixed-horizon rank estimates are ineffective. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling Set
namespace ParticleReview.Intrinsic
open Menu

/-- Include the initial row and all indices through the last completed
event. The marks need no common envelope on the state space. -/
theorem fixed_tail {Y : Type*} [MeasurableSpace Y] {ν : Measure Y} [IsProbabilityMeasure ν]
    {m : ℕ} {hm : 0 < m} (D : Run ν down hm) (C : Selector (ℝ × Y) Mix.Weight)
    {f : ℕ → ℝ × Y → ℝ} (hf : ∀ k, Measurable (f k))
    (hl : ∀ x, Tendsto (fun k => f k x) atTop (𝓝 0)) (n l : ℕ)
    {ε : ℝ} (hε : 0 < ε) :
    Tendsto (fun k => (targetLaw (Plateau.witness m hm) (prior ν) n).real
      {ζ | ∃ j ≤ l, ε ≤ |Real.sqrt (population n) *
        D.mixed.targetTotal C n ζ j (f k)|}) atTop (𝓝 0) := by
  let μ := targetLaw (Plateau.witness m hm) (prior ν) n
  let X := fun k j ζ => |Real.sqrt (population n) * D.mixed.targetTotal C n ζ j (f k)|
  let E := fun k => {ζ | ∃ j ≤ l, ε ≤ X k j ζ}
  have := D.mixedJoint
  have hE (k) : MeasurableSet (E k) := by
    have he : E k = ⋃ j ∈ Iic l, {ζ | ε ≤ X k j ζ} := by
      ext ζ
      simp only [E,mem_ofPred_eq,mem_iUnion,mem_Iic,exists_prop]
    rw [he]
    refine MeasurableSet.biUnion (finite_Iic l).countable fun j _ => ?_
    exact measurableSet_le measurable_const (continuous_abs.measurable.comp
      ((D.mixed.measurable_targetTotal C n j (hf k)).const_mul _))
  have hX (ζ) (j) : Tendsto (fun k => X k j ζ) atTop (𝓝 0) := by
    have hdead := tendsto_finsetSum (Finset.range j) fun i _ =>
      (hl (D.mixed.targetDeleted C n ζ (i+1))).const_mul (eventWeight n (i+1))
    have hlive := (tendsto_finsetSum Finset.univ fun i _ =>
      hl (D.mixed.targetLive C n ζ j i)).div_const (n+2 : ℝ)
    simpa only [X,Lift.targetTotal,Lift.targetDeadSum,Lift.targetLiveMean,mul_zero,
      Finset.sum_const_zero,zero_div,add_zero,abs_zero] using
      ((hdead.add (hlive.const_mul (remainingWeight n j))).const_mul
        (Real.sqrt (population n))).abs
  have he (ζ) : ∀ᶠ k in atTop, ζ ∈ E k ↔ ζ ∈ (∅ : Set _) := by
    filter_upwards [(eventually_all_finite (finite_Iic l)).mpr
      (fun j _ => (hX ζ j).eventually_lt_const hε)] with k hk
    exact iff_of_false (fun ⟨j,hj,e⟩ => (hk j hj).not_ge e) (notMem_empty _)
  have hp := tendsto_measure_of_tendsto_indicator_of_isFiniteMeasure atTop μ hE he
  rw [measure_empty] at hp
  change Tendsto (fun k => μ.real (E k)) atTop (𝓝 0)
  simpa only [Measure.real,Function.comp_def,ENNReal.toReal_zero] using
    (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp hp

end ParticleReview.Intrinsic
