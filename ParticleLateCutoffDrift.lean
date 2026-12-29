module

public import ParticleLateSmallNoise
public import ParticleLateSmallKernelRank
import RefreshGaussianRows
import KernelComparison

/-! # Lower drift bound for the quadrature of a rank indicator

A seed inside the strict cut keeps its mark unless an attempt moves
it out. The probability cost is at most a constant times the current
maximum rank. The cumulative loss therefore acts multiplicatively on
the completed total, even if there are ties at the cutoff. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {C : ℝ}

private theorem rank_kernel_lower (h : WalkBound M C) (a : ℝ) {q : ℝ} (hq : 0 ≤ q)
    (x : Point d) : (1-C*q) * rankMark M a x ≤ replacementTest M q (rankMark M a) x := by
  rcases lt_or_ge (M.mass x) a with hx|hx
  · have he := h.change (v := 0) le_rfl (by rw [mul_zero]; exact Real.exp_nonneg _) hq
      (rankMark_measurable M a) (rankMark_bound M a) x
    rw [late_kernel_zero,sub_zero,abs_of_nonneg hq] at he
    rw [show rankMark M a x = 1 from ite_eq_left hx] at he ⊢
    linarith only [(abs_le.mp he).1]
  · rw [show rankMark M a x = 0 from ite_eq_right hx.not_gt,mul_zero]
    suffices ∀ j : ℕ, 0 ≤ (attemptTest M q)^[j] (rankMark M a) from this M.T x
    intro j
    induction j with
    | zero => exact rankMark_nonneg M a
    | succ j ih => simpa only [Function.iterate_succ_apply'] using attemptTest_nonneg M q ih

private theorem rank_gap_lower (h : WalkBound M C) (a : ℝ) (n i : ℕ)
    (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M;
    -(C * S.currentMass n ω i * S.liveMean n ω i (rankMark M a)) - 2 / population n ≤
      predictiveGap S (rankMark M a) n ω i := by
  intro S
  let g := rankMark M a
  let q := S.currentMass n ω i
  let P := survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 g
  let L := S.liveMean n ω i
  have hP : |P - L (replacementTest M q g)| ≤ 2 / population n := by
    have ht := S.abs_survivorRefreshMean_sub_liveProduct n ω i (rankMark_bound M a)
    rw [mul_one,show refreshProduct M S.moves q g = replacementTest M q g by
      rw [show S.moves = _ from RefreshSchedule.gaussian_moves M,
        refreshProduct_gaussian_eq_replacementTest M _ _ (rankMark_measurable M a)
          (rankMark_bound M a)]] at ht
    exact ht
  have hL : (1-C*q) * L g ≤ L (replacementTest M q g) := by
    unfold L RefreshSchedule.liveMean
    rw [← mul_div_assoc,Finset.mul_sum]
    exact div_le_div_of_nonneg_right (Finset.sum_le_sum fun j _ =>
      rank_kernel_lower h a (S.currentMass_bounds n ω i).1 _) (by positivity)
  change -(C*q*L g) - 2 / population n ≤ P - L g
  linarith only [(abs_le.mp hP).1,hL]

private theorem relative_width (n k : ℕ) :
    eventWeight n (k+1) ≤ remainingWeight n k / population n := by
  have he : remainingWeight n (k+1) = remainingWeight n k * Real.exp (-(1/population n)) := by
    rw [remainingWeight, remainingWeight, ← Real.exp_add]
    push_cast
    congr 1
    unfold population
    ring
  simp only [eventWeight,Nat.add_sub_cancel,he,← mul_one_sub]
  exact (mul_le_mul_of_nonneg_left (show 1 - Real.exp (-(1/population n)) ≤ 1/population n by
    linarith only [Real.one_sub_le_exp_neg (1/population n)])
    (Real.exp_nonneg _)).trans_eq (by unfold remainingWeight; ring)

theorem rank_drift_lower (h : WalkBound M C) (a : ℝ) (n i : ℕ)
    (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M;
    -(C * (S.currentMass n ω i / population n) * gridTotal S (rankMark M a) n ω i) ≤
      eventWeight n (i+1) * (predictiveGap S (rankMark M a) n ω i + 2 / population n) := by
  intro S
  let q := S.currentMass n ω i
  let L := S.liveMean n ω i (rankMark M a)
  have hq : 0 ≤ q := (S.currentMass_bounds n ω i).1
  have hL : 0 ≤ L := div_nonneg (Finset.sum_nonneg fun _ _ => rankMark_nonneg ..) (by positivity)
  have ht : remainingWeight n i * L ≤ gridTotal S (rankMark M a) n ω i :=
    le_add_of_nonneg_left (Finset.sum_nonneg fun _ _ =>
      mul_nonneg (eventWeight_succ_pos ..).le (rankMark_nonneg ..))
  have hC := h.pos
  have he := mul_le_mul_of_nonneg_left ht (show 0 ≤ C * (q / population n) by
    unfold population; positivity)
  have hw := mul_le_mul_of_nonneg_right (relative_width n i) (show 0 ≤ C * q * L by positivity)
  have hg := mul_le_mul_of_nonneg_left (rank_gap_lower h a n i ω) (eventWeight_succ_pos n i).le
  change eventWeight n (i+1) * (-(C*q*L)-2 / population n) ≤ _ at hg
  change -(C*(q / population n)*_) ≤ _
  rw [show remainingWeight n i / population n * (C * q * L) =
        C * (q / population n) * (remainingWeight n i * L) by ring] at hw
  linarith only [hg,hw,he]

end ParticleReview.Shrinking
