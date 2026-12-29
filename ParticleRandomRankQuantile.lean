module

public import ParticleRandomRank
import Mathlib.Probability.CDF

/-! # A score threshold for each interior probability

At the lower quantile of the score distribution the left limit of the CDF
is at most the requested lower mass and its value is at least that mass.
This includes jumps, gaps, and unbounded score distributions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology
namespace ParticleReview.RandomRank

private theorem tail_threshold (ν : Measure ℝ) [IsProbabilityMeasure ν]
    {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c : ℝ, ν.real (Ioi c) ≤ t ∧ t ≤ ν.real (Ici c) := by
  let A := {x : ℝ | 1 - t ≤ cdf ν x}
  obtain ⟨a,ha⟩ := ((tendsto_cdf_atBot ν).eventually
    (gt_mem_nhds (sub_pos.mpr ht.2))).exists
  obtain ⟨b,hb⟩ := ((tendsto_cdf_atTop ν).eventually
    (lt_mem_nhds (sub_lt_self 1 ht.1))).exists
  have hn : A.Nonempty := ⟨b, hb.le⟩
  have hbd : BddBelow A := ⟨a, fun y hy =>
    le_of_not_gt fun h => ha.not_ge (le_trans hy ((monotone_cdf ν) h.le))⟩
  let c := sInf A
  have hright : 1 - t ≤ cdf ν c := by
    rw [← (cdf ν).iInf_Ioi_eq c]
    apply le_ciInf
    intro y
    obtain ⟨x,hx,hxy⟩ := exists_lt_of_csInf_lt hn y.property
    exact le_trans hx ((monotone_cdf ν) hxy.le)
  have hleft : Function.leftLim (cdf ν) c ≤ 1 - t := by
    apply le_of_tendsto ((monotone_cdf ν).tendsto_leftLim c)
    filter_upwards [self_mem_nhdsWithin] with y hy
    exact le_of_not_gt fun h => (show y < c from hy).not_ge (csInf_le hbd h.le)
  have hi : ν (Ioi c) = ENNReal.ofReal (1 - cdf ν c) := by
    simpa only [measure_cdf] using (cdf ν).measure_Ioi (tendsto_cdf_atTop ν) c
  have hc : ν (Ici c) = ENNReal.ofReal (1 - Function.leftLim (cdf ν) c) := by
    simpa only [measure_cdf] using (cdf ν).measure_Ici (tendsto_cdf_atTop ν) c
  refine ⟨c, ?_, ?_⟩
  · rw [measureReal_def, hi, ENNReal.toReal_ofReal (sub_nonneg.mpr (cdf_le_one ν c))]
    linarith
  · rw [measureReal_def, hc, ENNReal.toReal_ofReal (by linarith [ht.1])]
    linarith

variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

theorem exists_threshold (hL : Measurable L) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c, above μ L c ≤ t ∧ t ≤ atLeast μ L c := by
  have : IsProbabilityMeasure (μ.map L) :=
    (Measure.isProbabilityMeasure_map_iff hL.aemeasurable).mpr inferInstance
  obtain ⟨c,h₁,h₂⟩ := tail_threshold (μ.map L) ht
  rw [map_measureReal_apply hL measurableSet_Ioi] at h₁
  rw [map_measureReal_apply hL measurableSet_Ici] at h₂
  exact ⟨c,h₁,h₂⟩

/-- A fraction of the threshold atom completes the desired mass exactly.
If the atom has zero mass, use fraction zero. -/
theorem exists_fraction (hL : Measurable L) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    ∃ c s : ℝ, s ∈ Icc (0:ℝ) 1 ∧ above μ L c + s * atom μ L c = t := by
  obtain ⟨c,h₁,h₂⟩ := exists_threshold μ hL ht
  rw [← above_add_atom μ hL c] at h₂
  by_cases ha : atom μ L c = 0
  · exact ⟨c,0,left_mem_Icc.mpr zero_le_one, by linarith⟩
  have hp : 0 < atom μ L c := lt_of_le_of_ne measureReal_nonneg (Ne.symm ha)
  refine ⟨c, (t - above μ L c) / atom μ L c,
    ⟨div_nonneg (sub_nonneg.mpr h₁) hp.le, (div_le_one hp).mpr (by linarith)⟩, ?_⟩
  rw [div_mul_cancel₀ _ ha, add_sub_cancel]

end ParticleReview.RandomRank
