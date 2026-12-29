module

public import ParticleBandFluctuation
import RefreshNoiseMoment
import RefreshBirthKernel

/-! # Birth fluctuations between two strict cuts on the same row

Condition on the cloud and fresh deletion order. The squared difference
of the two marks is an indicator for the intervening strip. Orthogonality
then bounds the second moment of the weighted difference by the expected
sum of the strip probabilities.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private def gapMark (a b c : ℝ) (y : Point d) :=
  c * (rankMark M a y - rankMark M b y)

private theorem gapMark_measurable (a b c : ℝ) : Measurable (gapMark M a b c) :=
  ((rankMark_measurable M a).sub (rankMark_measurable M b)).const_mul _

private theorem gapMark_bound (a b c : ℝ) (y : Point d) :
    |gapMark M a b c y| ≤ |c| * (1 + 1) := by
  rw [gapMark,abs_mul]
  exact mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add (rankMark_bound M a y) (rankMark_bound M b y))) (abs_nonneg _)

private theorem gapMark_prediction (n i : ℕ) (ω : Noise M.toSamplerData n) (a b c : ℝ) :
    let S := RefreshSchedule.gaussian M
    survivorRefreshMean M S.moves (S.live n ω i) (ω.2 i).1 (gapMark M a b c) =
      c * (bandPrediction M a n ω i - bandPrediction M b n ω i) := by
  intro S
  let μ := S.survivorKernel n (S.live n ω i, (ω.2 i).1)
  have hi (t : ℝ) : Integrable (rankMark M t) μ := .of_bound
    (rankMark_measurable M t).aestronglyMeasurable 1 (ae_of_all _ (rankMark_bound M t))
  rw [← S.integral_survivorKernel n _ _ _ (gapMark_measurable M a b c) (gapMark_bound M a b c)]
  unfold gapMark
  rw [integral_const_mul,integral_sub (hi a) (hi b),
    S.integral_survivorKernel n _ _ _ (rankMark_measurable M a) (rankMark_bound M a),
    S.integral_survivorKernel n _ _ _ (rankMark_measurable M b) (rankMark_bound M b)]
  rfl

private theorem gapMark_mul {a b : ℝ} (h : b ≤ a) (c : ℝ) :
    gapMark M a b c * gapMark M a b c = gapMark M a b (c^2) := by
  funext y
  simp only [Pi.mul_apply,gapMark,rankMark,cutTest]
  split_ifs <;> linarith

private theorem gapMark_cov (n i : ℕ) (ω : Noise M.toSamplerData n) (a b c : ℝ)
    (hc : |c| ≤ 1) :
    (RefreshSchedule.gaussian M).birthPredictableCov n i (gapMark M a b c)
        (gapMark M a b c) ω ≤ |bandPrediction M a n ω i - bandPrediction M b n ω i| := by
  have hc' : c^2 ≤ 1 := by simpa using pow_le_one₀ (abs_nonneg _) hc (n := 2)
  have hu (t : ℝ) : c^2 * t ≤ |t| :=
    (mul_le_mul_of_nonneg_left (le_abs_self _) (sq_nonneg _)).trans
      (mul_le_of_le_one_left (abs_nonneg _) hc')
  unfold RefreshSchedule.birthPredictableCov
  refine (sub_le_self _ (mul_self_nonneg _)).trans ?_
  rcases le_total b a with h|h
  · rw [gapMark_mul M h,gapMark_prediction]
    exact hu _
  have he : gapMark M a b c * gapMark M a b c = gapMark M b a (c^2) := by
    rw [← gapMark_mul M h]
    funext y
    simp only [Pi.mul_apply,gapMark]
    ring
  rw [he,gapMark_prediction,abs_sub_comm]
  exact hu _

variable (x : Point d)

theorem band_birth_gap_integrable (J n : ℕ) (a b : ℝ) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    Integrable (fun ω => (∑ i ∈ Finset.range (completed n J), -bandCoeff M x n (i+1) *
      (S.birthInnovation n i (rankMark M a) ω -
        S.birthInnovation n i (rankMark M b) ω))^2) μ := by
  intro S μ
  have hi (i : ℕ) (t : ℝ) : MemLp (S.birthInnovation n i (rankMark M t)) 2 μ :=
    .of_bound (S.integrable_birthInnovation n i _ (rankMark_measurable M t)
      ⟨_,rankMark_bound M t⟩).aestronglyMeasurable _
      (ae_of_all _ (S.abs_birthInnovation_le n i _ (rankMark_bound M t)))
  exact (memLp_finsetSum _ fun i _ =>
    ((hi i a).sub (hi i b)).const_mul (-bandCoeff M x n (i+1))).integrable_sq

/-- The two innovations use the same newborn and the same deletion order. -/
theorem band_birth_gap (J n : ℕ) (a b : ℝ) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    (∫ ω, (∑ i ∈ Finset.range (completed n J), -bandCoeff M x n (i+1) *
      (S.birthInnovation n i (rankMark M a) ω -
        S.birthInnovation n i (rankMark M b) ω))^2 ∂μ) ≤
      ∑ i ∈ Finset.range (completed n J), ∫ ω,
        |bandPrediction M a n ω i - bandPrediction M b n ω i| ∂μ := by
  intro S μ
  let c (i : ℕ) := -bandCoeff M x n (i+1)
  let g (i : ℕ) := gapMark M a b (c i)
  have hg i : Measurable (g i) := gapMark_measurable M a b _
  have bg i : ∃ B, ∀ y, |g i y| ≤ B := ⟨_,gapMark_bound M a b _⟩
  have hi i : Integrable (S.birthPredictableCov n i (g i) (g i)) μ :=
    integrable_condExp.congr (S.condExp_birthInnovation_mul n i _ _ (hg i) (hg i) (bg i) (bg i))
  have he (i : ℕ) (ω : Noise M.toSamplerData n) :
      -bandCoeff M x n (i+1) * (S.birthInnovation n i (rankMark M a) ω -
        S.birthInnovation n i (rankMark M b) ω) = S.birthInnovation n i (g i) ω := by
    unfold RefreshSchedule.birthInnovation g
    rw [gapMark_prediction]
    simp only [bandPrediction,gapMark,c,S]
    ring
  simp_rw [he]
  conv_lhs => enter [2,ω]; rw [sq]
  rw [S.integral_birthInnovation_sum_mul n _ g g hg hg bg bg,
    integral_finsetSum _ (fun i _ => hi i)]
  refine Finset.sum_le_sum fun i _ => integral_mono (hi i)
    ((bandPrediction_integrable M a n i).sub (bandPrediction_integrable M b n i)).abs ?_
  exact fun ω => gapMark_cov M n i ω a b (c i)
    (by simpa only [c,abs_neg] using bandCoeff_bound M x n (i+1))

end ParticleReview.Shrinking
