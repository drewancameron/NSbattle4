module

public import ParticleLateRank
public import ParticleLateNoiseMax
public import ParticleShrinkingTotal
import RefreshGaussianRows
import RefreshDomination

/-! # Expected quadrature mass of a small strict cut

Allow the live cloud to contain arbitrarily many copies of any seed.
The predicted excess of the rank indicator is at most the proposal
bound plus the cost of removing one label. Exact event widths sum to
at most one, and the discounted innovation is centered.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {a C : ℝ}

theorem rank_prediction_le
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (n i : ℕ) (ω : Noise M.toSamplerData n) :
    predictiveGap (.gaussian M) (rankMark M a) n ω i ≤ 2 / population n + C * a := by
  let S := RefreshSchedule.gaussian M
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
  have hL : L (replacementTest M q g) ≤ L g + C * a := by
    unfold L RefreshSchedule.liveMean
    refine (div_le_div_of_nonneg_right
      (Finset.sum_le_sum (s := Finset.univ) fun j _ => hc q (S.live n ω i j))
      (by positivity : 0 ≤ (n+2:ℝ))).trans_eq ?_
    rw [Finset.sum_add_distrib,add_div,Finset.sum_const,Finset.card_univ,nsmul_eq_mul]
    simp only [Label,Fintype.card_fin,Nat.cast_add,Nat.cast_ofNat,
      mul_div_cancel_left₀ _ (by positivity : (n:ℝ) + 2 ≠ 0)]
    rfl
  change P - L g ≤ _
  linarith only [(abs_le.mp hP).2,hL]

theorem rank_grid_integrable (S : RefreshSchedule M) (a : ℝ) (n i : ℕ) :
    Integrable (fun ω => gridTotal S (rankMark M a) n ω i) (runLaw M.toSamplerData n) :=
  Integrable.of_bound (measurable_gridTotal S (rankMark_measurable M a) n i).aestronglyMeasurable
    1 (ae_of_all _ fun ω => abs_gridTotal S (rankMark_bound M a) n ω i)

private theorem rank_grid_le (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (n k : ℕ) (ω : Noise M.toSamplerData n) :
    let S := RefreshSchedule.gaussian M
    let g := rankMark M a
    gridTotal S g n ω k ≤ gridTotal S g n ω 0 +
      lateNoise S g n 0 k ω / Real.sqrt (population n) + (4 / population n + C * a) := by
  intro S g
  have hN : 0 < population n := by unfold population; positivity
  have hR : 0 < Real.sqrt (population n) := Real.sqrt_pos.mpr hN
  have ha0 := ha.1
  have hp : latePredictive S g n 0 k ω ≤ Real.sqrt (population n) * (2 / population n + C * a) := by
    apply mul_le_mul_of_nonneg_left _ hR.le
    refine (Finset.sum_le_sum (s := Finset.Ico 0 k) fun i _ =>
      mul_le_mul_of_nonneg_left (rank_prediction_le hc n i ω) (eventWeight_succ_pos n i).le).trans ?_
    rw [← Finset.sum_mul]
    have hw : ∑ i ∈ Finset.Ico 0 k, eventWeight n (i+1) ≤ 1 := by
      simpa [remainingWeight] using eventWeight_Ico_le n 0 k
    exact mul_le_of_le_one_left (by positivity) hw
  have hw := (le_abs_self _).trans (abs_lateWidth_le S (rankMark_bound M a) n ω (Nat.zero_le k))
  rw [show remainingWeight n 0 = 1 by simp [remainingWeight],mul_one,mul_one] at hw
  have he : 2 / Real.sqrt (population n) =
      Real.sqrt (population n) * (2 / population n) := by
    field_simp
    rw [Real.sq_sqrt hN.le]
  rw [he] at hw
  apply le_of_mul_le_mul_left _ hR
  rw [mul_add,mul_add,mul_div_cancel₀ _ hR.ne']
  rw [show (4:ℝ) / population n = 2 / population n + 2 / population n by ring]
  change lateWidth S g n 0 k ω ≤ _ at hw
  linarith only [gridTotal_late S g n ω (Nat.zero_le k),hp,hw]

theorem rank_grid_mean_le (ha : a ∈ Icc (0:ℝ) 1) (hC : 0 ≤ C)
    (hc : ∀ q x, replacementTest M q (rankMark M a) x ≤ rankMark M a x + C * a)
    (n k : ℕ) :
    (∫ ω, gridTotal (.gaussian M) (rankMark M a) n ω k ∂runLaw M.toSamplerData n) ≤
      a + (4 / population n + C * a) := by
  let S := RefreshSchedule.gaussian M
  let μ := runLaw M.toSamplerData n
  let g := rankMark M a
  have h := lateNoise_martingale S (rankMark_measurable M a) (rankMark_bound M a) n 0
  have hz : (∫ ω, lateNoise S g n 0 k ω ∂μ) = 0 := by
    rw [← integral_condExp ((completedFiltration M.toSamplerData n).le 0),
      integral_congr_ae (h.condExp_ae_eq (Nat.zero_le k))]
    simp [lateNoise]
  have hi := rank_grid_integrable S a n 0
  have hw := (h.integrable k).div_const (Real.sqrt (population n))
  have he : (∫ ω, gridTotal S g n ω 0 ∂μ) = a := by
    have hh := S.integral_recordMean_zero n (rankMark_measurable M a) (rankMark_bound M a)
    rw [integral_rankMark M ha] at hh
    simpa [gridTotal,remainingWeight,RefreshSchedule.recordMean,g] using hh
  refine (integral_mono (rank_grid_integrable S a n k)
    ((hi.add hw).add (integrable_const _)) (rank_grid_le ha hC hc n k)).trans_eq ?_
  change (∫ ω, gridTotal S g n ω 0 + lateNoise S g n 0 k ω / Real.sqrt (population n) +
    (4 / population n + C * a) ∂μ) = _
  have hsum : Integrable (fun ω => gridTotal S g n ω 0 +
    lateNoise S g n 0 k ω / Real.sqrt (population n)) μ := hi.add hw
  rw [integral_add hsum (integrable_const _),integral_add hi hw,integral_div,hz,
    integral_const,probReal_univ,one_smul,zero_div,add_zero,he]

end ParticleReview.Shrinking
