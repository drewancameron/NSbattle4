module

public import ParticleShrinkingIndex

/-! # The two sides of a shrinking first-hit inequality

The geometric factor between adjacent weights cancels the previous
live remainder. This keeps the estimate uniform even at very late hits. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking

theorem weight_one_tendsto : Tendsto (fun n => remainingWeight n 1) atTop (𝓝 1) := by
  have ht : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h := (ht.const_div_atTop (-1)).rexp
  simpa [remainingWeight, population] using h

theorem weight_pred (n k : ℕ) (hk : 1 ≤ k) :
    remainingWeight n 1 * remainingWeight n (k-1) = remainingWeight n k := by
  rw [← weight_succ, Nat.sub_add_cancel hk]

/-- A is the previous completed total, B the current one, q the adjacent
weight ratio, w the current weight and u the weight divided by tolerance.
The two middle hypotheses are the comparison at the previous and current
indices after multiplication by the appropriate positive factors. -/
theorem ratio_squeeze {Z A B q w u L ε : ℝ}
    (hZ : Z ≤ 1) (he : 0 < ε) (hq : 0 ≤ q) (hq1 : q ≤ 1) (hs : 1 - ε < q)
    (hw : w < ε) (hu0 : 0 ≤ u) (hu : u ≤ 1) (hl : 1 - ε < L)
    (ha : |A - Z| < ε) (hb : |B - Z| < ε)
    (hprev : q*A - w ≤ u) (hnow : u*L ≤ B) :
    |u - Z| < 3*ε := by
  have h1 := mul_le_mul_of_nonneg_left (abs_lt.mp ha).1.le hq
  have h2 := mul_le_mul_of_nonneg_left hZ (sub_nonneg.mpr hq1)
  have h3 := mul_le_mul_of_nonneg_right hq1 he.le
  apply abs_lt.mpr
  constructor
  · nlinarith only [h1,h2,h3,hs,hw,hprev]
  · have h5 := mul_le_mul_of_nonneg_left (show 1 - L ≤ ε by linarith) hu0
    nlinarith only [h5,hnow, (abs_lt.mp hb).2, he, mul_le_mul_of_nonneg_right hu he.le]

end ParticleReview.Shrinking
