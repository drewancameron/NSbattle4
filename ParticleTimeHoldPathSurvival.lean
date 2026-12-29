module

public import ParticleRareHistory

/-! # Survival at a completed event is determined by the observed prefix -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Positivity guarantees that the numerical stop index represents an
actual hit, so survival is exactly failure of all earlier strict tests. -/
theorem time_hold_survival_measurable (M : Model d) (n j : ℕ) {δ : ℝ} (hδ : 0 < δ) :
    MeasurableSet[completedFiltration M.toSamplerData n j]
      {ω | j < stopIndex M.toSamplerData n ω δ} := by
  let D := M.toSamplerData
  have he : {ω | j < stopIndex D n ω δ} =
      {ω | ∀ k ≤ j, 1 ≤ k → δ * deadSum D n ω k ≤ liveRemainder D n ω k} := by
    ext ω
    constructor
    · intro h k hk hk'
      exact le_of_not_gt fun hh => (not_lt_of_ge
        ((stopIndex_le_of_hit D n ω δ hk' hh).trans hk)) h
    · intro h
      obtain ⟨hk, hh⟩ := stopIndex_spec D n ω δ (stopExists_of_pos M n ω hδ)
      exact lt_of_not_ge fun hj => hh.not_ge (h _ hj hk)
  let : MeasurableSpace (Noise D n) := completedFiltration D n j
  change MeasurableSet {ω | j < stopIndex D n ω δ}
  simp only [he, Set.ofPred_forall]
  refine MeasurableSet.iInter fun k => MeasurableSet.iInter fun hk =>
    MeasurableSet.iInter fun _ => ?_
  have hX := (Rare.live_completed D n k).mono ((completedFiltration D n).mono hk) le_rfl
  have hr : Measurable (fun ω => liveMean D n ω k D.likelihood) :=
    (Finset.measurable_sum _ fun i _ => D.likelihood_measurable.comp hX.eval).div_const _
  have hd : Measurable (fun ω => deadSum D n ω k) := by
    refine Finset.measurable_fun_sum _ fun i hi => ?_
    have hle := (deletionSigma_le_completed_succ D n i).trans
      ((completedFiltration D n).mono ((Finset.mem_range.mp hi).trans_le hk))
    exact (D.likelihood_measurable.comp
      ((measurable_deleted_deletionHistory D n i).mono hle le_rfl)).const_mul _
  exact measurableSet_le (hd.const_mul δ) (hr.const_mul (remainingWeight n k))

end ParticleReview.Shrinking
