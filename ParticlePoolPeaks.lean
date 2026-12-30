module

public import ParticlePoolFormula
public import ParticleMenuPeaksCrossing

/-! # Two independent candidates across the split and loss of a peak

From the left maximum at 1/4, measure arrival in the fixed right component
of the level-four cut. As the cut tightens through the saddle, competitors
outside that component become less frequent. Above four the part of the
component still eligible shrinks, and it vanishes at five. The calculation
concerns one transition from the specified seed.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.TwinPeaks

/-- The seed has score six. The test is the indicator of (5/8, 7/8). -/
def poolRight (c : ℝ) : ℝ :=
  Pool.op unitDraw 2 (RandomRank.scoreRank unitDraw score)
    (RandomRank.above unitDraw score c) rightMark (1/4)

private theorem pool_right_integral (c : ℝ) :
    poolRight c = (3 - RandomRank.above unitDraw score c) / 3 *
      (∫ y, if c < score y then rightMark y else 0 ∂unitDraw) := by
  have hm : Pool.mass unitDraw (RandomRank.scoreRank unitDraw score)
      (RandomRank.above unitDraw score c) = RandomRank.above unitDraw score c := by
    unfold Pool.mass
    refine Eq.trans ?_ (integral_indicator_one (μ := unitDraw)
      (show MeasurableSet {x | c < score x} from measurableSet_lt measurable_const measurable_score))
    apply integral_congr_ae
    filter_upwards [ae_scoreRank_cut c] with y hy
    change (RandomRank.scoreRank unitDraw score y < RandomRank.above unitDraw score c) =
      (c < score y) at hy
    by_cases h : c < score y <;> simp [hy,h,Set.indicator]
  have he : (∫ y, if RandomRank.scoreRank unitDraw score y < RandomRank.above unitDraw score c
      then rightMark y else 0 ∂unitDraw) = ∫ y, if c < score y then rightMark y else 0 ∂unitDraw := by
    apply integral_congr_ae
    filter_upwards [ae_scoreRank_cut c] with y hy
    change (RandomRank.scoreRank unitDraw score y < RandomRank.above unitDraw score c) =
      (c < score y) at hy
    by_cases h : c < score y <;> simp [hy,h]
  have h0 : rightMark (1/4) = 0 := by norm_num [rightMark,Set.indicator]
  rw [poolRight, Pool.op_eq _ _ (RandomRank.measurable_scoreRank _ measurable_score)
    rightMark_measurable rightMark_bound, hm, he, h0, mul_zero, zero_add]
  congr 1
  norm_num [Pool.rate, Finset.sum_range_succ]
  ring

theorem pool_right_through_four {c : ℝ} (hc : c ≤ 4) :
    poolRight c = (3 - RandomRank.above unitDraw score c) / 12 := by
  have e : (fun y => if c < score y then rightMark y else 0) = rightMark := by
    funext y
    by_cases h : y ∈ Ioo (5/8:ℝ) (7/8)
    · have hy : y ∈ {x | 4 < score x} := by rw [cut_four]; exact Or.inr h
      exact ite_eq_left (hc.trans_lt hy)
    · simp [rightMark,h]
  have hm : (∫ y, rightMark y ∂unitDraw) = 1/4 := by
    simpa using rightMark_moment (p := 1) (by decide)
  rw [pool_right_integral, e, hm]
  ring

theorem pool_right_shrinking {c : ℝ} (hc : 4 ≤ c) (hu : c ≤ 5) :
    poolRight c = (1 + 2*c) * (5-c) / 48 := by
  have e : (fun y => if c < score y then rightMark y else 0) =
      (Ioo ((c+1)/8) ((11-c)/8)).indicator (1 : ℝ → ℝ) := by
    funext y
    have h : c < score y ↔ y ∈ Ioo ((c-4)/8) ((8-c)/8) ∪ Ioo ((c+1)/8) ((11-c)/8) :=
      Set.ext_iff.mp (cut_union (by linarith : 1 ≤ c)) y
    by_cases hr : y ∈ Ioo ((c+1)/8) ((11-c)/8)
    · have h1 := h.mpr (Or.inr hr)
      have h2 : y ∈ Ioo (5/8:ℝ) (7/8) := ⟨by linarith [hr.1], by linarith [hr.2]⟩
      simp [h1,rightMark,h2,hr]
    · by_cases h1 : c < score y
      · have hl := (h.mp h1).resolve_right hr
        have h2 : y ∉ Ioo (5/8:ℝ) (7/8) := fun ht => by linarith [ht.1,hl.2]
        simp [rightMark,h2,hr]
      · simp [h1,hr]
  rw [pool_right_integral, above_split_high hc hu, e, integral_indicator_one measurableSet_Ioo,
    mass_inside (by linarith) (by linarith) (by linarith)]
  ring

theorem pool_right_gone {c : ℝ} (hc : 5 ≤ c) : poolRight c = 0 := by
  have e : (fun y => if c < score y then rightMark y else 0) = fun _ => 0 := by
    funext y
    by_cases h : c < score y
    · have hy : y ∈ {x | 5 < score x} := hc.trans_lt h
      rw [cut_five] at hy
      have h2 : y ∉ Ioo (5/8:ℝ) (7/8) := fun ht => by linarith [ht.1,hy.2]
      simp [rightMark,h2]
    · simp [h]
  rw [pool_right_integral, e, integral_zero, mul_zero]

theorem pool_right_values :
    poolRight (13/4) = 65/384 ∧ poolRight (7/2) = 11/64 ∧
    poolRight 4 = 3/16 ∧ poolRight (9/2) = 5/48 ∧ poolRight 5 = 0 := by
  rw [pool_right_through_four (c := 13/4) (by norm_num), above_low,
    pool_right_through_four (c := 7/2) (by norm_num), above_saddle,
    pool_right_through_four le_rfl, above_four,
    pool_right_shrinking (c := 9/2) (by norm_num) (by norm_num), pool_right_gone le_rfl]
  norm_num

theorem pool_right_order :
    0 < poolRight (13/4) ∧ poolRight (13/4) < poolRight (7/2) ∧
    poolRight (7/2) < poolRight 4 ∧ poolRight 4 > poolRight (9/2) ∧
    poolRight (9/2) > poolRight 5 ∧ poolRight 5 = 0 := by
  obtain ⟨h₁,h₂,h₃,h₄,h₅⟩ := pool_right_values
  rw [h₁,h₂,h₃,h₄,h₅]
  norm_num

/-- Every cut from the connected through the one-peak examples strictly
admits the seed. The seed contributes zero to the right-hand mark. -/
theorem pool_right_seed {c : ℝ} (hc : 3 < c) (hu : c < 6) :
    RandomRank.scoreRank unitDraw score (1/4) < RandomRank.above unitDraw score c ∧
      rightMark (1/4) = 0 := by
  constructor
  · rw [RandomRank.scoreRank, peak_values.1, above_single (c := 6) (by norm_num) le_rfl,
      sub_self, zero_div]
    exact (above_mem_Ioo hc hu).1
  · norm_num [rightMark,Set.indicator]

theorem pool_right_increasing : StrictMonoOn poolRight (Icc 3 4) := by
  intro a ha b hb hab
  rw [pool_right_through_four ha.2,pool_right_through_four hb.2]
  rcases lt_or_ge a (7/2) with ha'|ha'
  · rw [above_joined ha.1 ha']
    rcases lt_or_ge b (7/2) with hb'|hb'
    · rw [above_joined hb.1 hb']
      linarith
    · rw [above_split_low hb' hb.2]
      linarith
  · rw [above_split_low ha' ha.2, above_split_low (ha'.trans hab.le) hb.2]
    linarith

theorem pool_right_decreasing : StrictAntiOn poolRight (Icc 4 5) := by
  intro a ha b hb hab
  rw [pool_right_shrinking ha.1 ha.2, pool_right_shrinking hb.1 hb.2]
  nlinarith [mul_pos (sub_pos.mpr hab) (show 0 < 2*a + 2*b - 9 by linarith [ha.1])]

end ParticleReview.TwinPeaks
