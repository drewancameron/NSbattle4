module

public import ParticleMixExamples
public import ParticleMixFallback

/-! # A raw covariance fit that is singular on every cloud

Use the band indicator as both coordinates of the unregularized
covariance rule on the curved ridge. The covariance matrix has rank at
most one on every cloud and on every fluid cut. While the cut extends
outside the band the reference weight is one. From the band crossing onward the
trace vanishes and the rule returns one half. The deterministic clock
therefore jumps at the crossing and has zero trace on a whole half-line
of times. This file records the two formulas only. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.CurvedRidge
open Menu Mix.Covariance

/-- Unregularized covariance weight with both coordinates equal to the
band indicator, evaluated on the strict fluid cut. -/
def rawClock : ℝ → Mix.Weight :=
  Mix.value prior (RandomRank.scoreRank prior score) (features feature feature) raw

/-- The same rule on the N−1 survivors of the labelled cloud. -/
def rawFit : Selector (ℝ × ℝ) Mix.Weight :=
  Mix.borelFit (RandomRank.scoreRank prior score)
    (RandomRank.measurable_scoreRank prior measurable_score) (features feature feature)
    (measurable_features measurable_feature measurable_feature) raw measurable_raw

/-- Real division by a zero trace gives the fallback one half. -/
private theorem half_add (v : ℝ) : 1/2 + v / (v + v) = if v = 0 then 1/2 else 1 := by
  split_ifs with h
  · rw [h, zero_div, add_zero]
  · rw [show v / (v + v) = 1/2 by field_simp; ring]
    norm_num

/-- The population trace is twice the Bernoulli variance of the band
fraction on the cut. It is positive strictly before the band crossing. -/
theorem rawSpread_pos {s : ℝ} (hs : 0 ≤ s) (h : s < bandTime (1/8)) :
    0 < spreadAt prior (RandomRank.scoreRank prior score) feature s := by
  have hr : 0 < r s := Real.exp_pos _
  have hp : 0 < featureMass := lt_of_lt_of_le (by norm_num) featureMass_bounds.1
  have hq : featureMass / r s < 1 := by
    rw [div_lt_one hr, featureMass, ← mass_bandTime (by norm_num)]
    exact Real.exp_lt_exp.mpr (neg_lt_neg h)
  rw [spread_eq hs, min_eq_left hq.le]
  nlinarith [div_pos hp hr]

/-- The trace of the limiting covariance vanishes exactly from the band
crossing onward. -/
theorem rawTrace_eq_zero_iff {s : ℝ} (hs : 0 ≤ s) :
    spreadAt prior (RandomRank.scoreRank prior score) feature s +
      spreadAt prior (RandomRank.scoreRank prior score) feature s = 0 ↔ bandTime (1/8) ≤ s := by
  constructor
  · intro h
    by_contra hn
    linarith [rawSpread_pos hs (not_le.mp hn)]
  · intro h
    rw [spread_band h, add_zero]

/-- Before the band crossing the reference rule uses the first move. From the
crossing onward the trace is zero and the two moves are equally likely. -/
theorem rawClock_eq {s : ℝ} (hs : 0 ≤ s) :
    (rawClock s : ℝ) = if s < bandTime (1/8) then 1 else 1/2 := by
  let z := RandomRank.scoreRank prior score
  have hc : (rawClock s : ℝ) = max 0 (min 1 (1/2 + spreadAt prior z feature s /
      (spreadAt prior z feature s + spreadAt prior z feature s))) := by
    change max 0 (min 1 (1/2 + (cutMean prior z (fun u => feature u * feature u) s -
      cutMean prior z feature s * cutMean prior z feature s) /
      (spreadAt prior z feature s + spreadAt prior z feature s))) = _
    rw [show (fun u => feature u * feature u) = fun u => feature u ^ 2 from
      funext fun u => (sq _).symm, ← sq]
    rfl
  rw [hc, half_add]
  split_ifs with h₁ h₂ h₂
  · exact absurd h₁ (rawSpread_pos hs h₂).ne'
  · norm_num
  · norm_num
  · exact absurd (spread_band (not_lt.mp h₂)) h₁

/-- On a cloud whose survivors agree on band membership the fit returns
one half. On every other cloud it returns one. All N−1 survivors count. -/
theorem rawFit_eq (n k : ℕ) (X : Label n → ℝ × ℝ) (o : OrderCode n) :
    (rawFit.c n k X o : ℝ) =
      if physicalSpread (RandomRank.scoreRank prior score) feature X o = 0 then 1/2 else 1 := by
  have hc : Mix.Covariance.physicalCov (RandomRank.scoreRank prior score) feature feature X o =
      physicalSpread (RandomRank.scoreRank prior score) feature X o := by
    unfold Mix.Covariance.physicalCov physicalSpread
    rw [show (fun u => feature u * feature u) = fun u => feature u ^ 2 from
      funext fun u => (sq _).symm, ← sq]
  unfold rawFit
  rw [raw_fit _ measurable_feature measurable_feature, hc, half_add]

end ParticleReview.CurvedRidge
