module

public import ParticleRandomRankQuantile
public import ParticleRandomRankSlice

/-! # Uniform law of the randomized rank

The slice bounds at every interior probability pin down the closed CDF,
including both endpoints. The argument permits any mixture of score atoms
and continuous components on an arbitrary measurable space. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.RandomRank
variable {E : Type*} [MeasurableSpace E] (μ : Measure E) [IsProbabilityMeasure μ]
  {L : E → ℝ}

theorem rank_sandwich (hL : Measurable L) {t : ℝ} (ht : t ∈ Ioo (0:ℝ) 1) :
    (μ.prod unitDraw).real {p | rank μ L p < t} ≤ t ∧
    t ≤ (μ.prod unitDraw).real {p | rank μ L p ≤ t} := by
  obtain ⟨c,s,hs,rfl⟩ := exists_fraction μ hL ht
  exact slice_bounds μ hL c hs

/-- Comparing with nearby interior probabilities also handles t = 0 and t = 1. -/
theorem rank_cdf (hL : Measurable L) {t : ℝ} (ht : t ∈ Icc (0:ℝ) 1) :
    (μ.prod unitDraw).real {p | rank μ L p ≤ t} = t := by
  apply le_antisymm
  · apply le_of_not_gt
    intro h
    obtain ⟨s,hs,hp⟩ := exists_between h
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨ht.1.trans_lt hs, hp.trans_le measureReal_le_one⟩
    exact hp.not_ge ((measureReal_mono fun _ hx => lt_of_le_of_lt hx hs).trans
      (rank_sandwich μ hL hs').1)
  · apply le_of_not_gt
    intro h
    obtain ⟨s,hp,hs⟩ := exists_between h
    have hs' : s ∈ Ioo (0:ℝ) 1 := ⟨lt_of_le_of_lt measureReal_nonneg hp, hs.trans_le ht.2⟩
    exact hp.not_ge ((rank_sandwich μ hL hs').2.trans
      (measureReal_mono fun _ hx => le_trans hx hs.le))

private theorem cdf_clamp (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (h : ∀ t ∈ Icc (0:ℝ) 1, ν.real (Iic t) = t) (t : ℝ) :
    ν.real (Iic t) = max 0 (min t 1) := by
  rcases le_total 0 t with ht|ht
  · rcases le_total t 1 with hu|hu
    · rw [min_eq_left hu, max_eq_right ht, h t ⟨ht,hu⟩]
    rw [min_eq_right hu, max_eq_right zero_le_one]
    exact le_antisymm measureReal_le_one
      ((h 1 (right_mem_Icc.mpr zero_le_one)).ge.trans (measureReal_mono (Iic_subset_Iic.mpr hu)))
  · rw [min_eq_left (ht.trans zero_le_one), max_eq_left ht]
    exact le_antisymm ((measureReal_mono (Iic_subset_Iic.mpr ht)).trans
      (h 0 (left_mem_Icc.mpr zero_le_one)).le) measureReal_nonneg

/-- The refined upper rank is exactly uniform for any measurable real score. -/
theorem map_rank (hL : Measurable L) :
    (μ.prod unitDraw).map (rank μ L) = unitDraw := by
  have hm := measurable_rank μ hL
  have : IsProbabilityMeasure ((μ.prod unitDraw).map (rank μ L)) :=
    (Measure.isProbabilityMeasure_map_iff hm.aemeasurable).mpr inferInstance
  apply Measure.ext_of_Iic
  intro t
  rw [← ofReal_measureReal, ← ofReal_measureReal (μ := unitDraw)]
  congr 1
  refine (cdf_clamp _ ?_ t).trans (cdf_clamp unitDraw (fun _ hs => unit_mass_Iic hs) t).symm
  intro s hs
  rw [map_measureReal_apply hm measurableSet_Iic]
  exact rank_cdf μ hL hs

theorem rank_preserving (hL : Measurable L) :
    MeasurePreserving (rank μ L) (μ.prod unitDraw) unitDraw :=
  ⟨measurable_rank μ hL, map_rank μ hL⟩

theorem ae_rank_mem (hL : Measurable L) :
    ∀ᵐ p ∂μ.prod unitDraw, rank μ L p ∈ Ioo (0:ℝ) 1 :=
  (rank_preserving μ hL).quasiMeasurePreserving.ae (ae_restrict_mem measurableSet_Ioo)

end ParticleReview.RandomRank
