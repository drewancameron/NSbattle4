module

public import ParticleMenuSpreadGeometry
public import ParticleMenuNativeSpread
public import ParticleMenuSwitch

/-! # A physical variance switch for the two unequal peaks

At the score cuts three, four and five the surviving prior has respectively
one, two and one components. The variance of the clipped coordinate selects
different menu entries on two intervals before or at time log 4. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.TwinPeaks
open Menu

/-- The strict rank and score cuts agree up to a null set. -/
theorem ae_scoreRank_cut (c : ℝ) :
    {x | RandomRank.scoreRank unitDraw score x < RandomRank.above unitDraw score c} =ᵐ[unitDraw]
      {x | c < score x} := by
  have : NullSingletonClass unitDraw := by unfold unitDraw; infer_instance
  have hn : ∀ᵐ x ∂unitDraw, RandomRank.scoreRank unitDraw score x ≠ RandomRank.above unitDraw score c :=
    (RandomRank.scoreRank_preserving unitDraw measurable_score).quasiMeasurePreserving.ae
      (show ∀ᵐ z ∂unitDraw, z ≠ RandomRank.above unitDraw score c from
        measure_eq_zero_iff_ae_notMem.mp (measure_singleton _))
  filter_upwards [hn] with x hx
  apply propext
  change RandomRank.above unitDraw score (score x) < RandomRank.above unitDraw score c ↔ c < score x
  exact ⟨fun he => lt_of_not_ge fun h => he.not_ge (RandomRank.above_antitone _ _ h),
    fun he => lt_of_le_of_ne (RandomRank.above_antitone _ _ he.le) hx⟩

theorem spreadAt_cut {s c : ℝ} (hs : r s = RandomRank.above unitDraw score c) :
    spreadAt unitDraw (RandomRank.scoreRank unitDraw score) feature s =
      (∫ x in {x | c < score x}, feature x ^ 2 ∂unitDraw) / RandomRank.above unitDraw score c -
      ((∫ x in {x | c < score x}, feature x ∂unitDraw) / RandomRank.above unitDraw score c) ^ 2 := by
  unfold spreadAt cutMean
  rw [hs, Measure.restrict_congr_set (ae_scoreRank_cut c)]

theorem spread_zero :
    spreadAt unitDraw (RandomRank.scoreRank unitDraw score) feature 0 = 1/12 := by
  rw [spreadAt_cut (c := 3) (by simp [r, above_three]), cut_three_feature,
    cut_three_feature_sq, above_three]
  norm_num

theorem spread_two_peaks :
    spreadAt unitDraw (RandomRank.scoreRank unitDraw score) feature (-Real.log (3/4)) = 41/576 := by
  rw [spreadAt_cut (c := 4) (by rw [r, neg_neg, Real.exp_log (by norm_num), above_four])]
  exact cut_four_variance

theorem spread_log_four :
    spreadAt unitDraw (RandomRank.scoreRank unitDraw score) feature (Real.log 4) = 1/192 := by
  rw [spreadAt_cut (c := 5) (by rw [r, Real.exp_neg, Real.exp_log (by norm_num), above_five, one_div])]
  exact cut_five_variance

variable {d : ℕ} {M : Model d} {K : Bool → Fin M.T → Kernel ℝ ℝ}
  (D : Lift M unitDraw (RandomRank.scoreRank unitDraw score) K)

/-- Every threshold strictly between the endpoint spreads gives two
positive intervals with different choices, within the same finite horizon. -/
theorem switch_intervals {b : ℝ} (hb : b ∈ Ioo (1/192) (1/12)) :
    ∃ η > 0, η < Real.log 4 / 2 ∧
      (∀ s ∈ Icc 0 η, D.switchClock feature b s = true) ∧
      (∀ s ∈ Icc (Real.log 4 - η) (Real.log 4), D.switchClock feature b s = false) := by
  let g := spreadAt unitDraw (RandomRank.scoreRank unitDraw score) feature
  have hc : Continuous g := D.continuous_spreadAt measurable_feature abs_feature_le
  have h₀ : b < g 0 := hb.2.trans_eq spread_zero.symm
  have h₁ : g (Real.log 4) < b := spread_log_four.trans_lt hb.1
  obtain ⟨u,hu,hu'⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt continuous_const hc).mem_nhds h₀)
  obtain ⟨v,hv,hv'⟩ := Metric.mem_nhds_iff.mp ((isOpen_lt hc continuous_const).mem_nhds h₁)
  obtain ⟨η,hη,h⟩ := exists_between (lt_min (lt_min hu hv)
    (half_pos (Real.log_pos (show (1:ℝ) < 4 by norm_num))))
  obtain ⟨huη,hvη⟩ := lt_min_iff.mp (lt_min_iff.mp h).1
  refine ⟨η,hη,(lt_min_iff.mp h).2,?_,?_⟩
  · rintro s ⟨hs,hs'⟩
    rw [Lift.switchClock, D.fluidSpread_eq measurable_feature, gate_eq_true]
    apply hu'
    rw [Metric.mem_ball, Real.dist_eq, sub_zero, abs_of_nonneg hs]
    exact hs'.trans_lt huη
  · rintro s ⟨hs,hs'⟩
    rw [Lift.switchClock, D.fluidSpread_eq measurable_feature, gate_eq_false]
    apply le_of_lt
    apply hv'
    rw [Metric.mem_ball, Real.dist_eq, abs_of_nonpos (sub_nonpos.mpr hs')]
    linarith

/-- An unambiguous threshold makes the oracle switch on a finite horizon. -/
theorem switch_threshold :
    ∃ b ∈ Ioo (1/192) (1/12),
      (∀ᵐ s ∂volume.restrict (Ioi (0:ℝ)), fluidSpread M (feature ∘ D.encode) s ≠ b) ∧
      ∃ η > 0, η < Real.log 4 / 2 ∧
        (∀ s ∈ Icc 0 η, D.switchClock feature b s = true) ∧
        (∀ s ∈ Icc (Real.log 4 - η) (Real.log 4), D.switchClock feature b s = false) := by
  obtain ⟨b,hb,hne⟩ := good_threshold_between
    (D.continuous_fluidSpread measurable_feature abs_feature_le).measurable
    (show (1:ℝ)/192 < 1/12 by norm_num)
  exact ⟨b,hb,ae_restrict_of_ae hne,switch_intervals D hb⟩

end ParticleReview.TwinPeaks
