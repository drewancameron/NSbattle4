module

public import ParticleLateScoreStep
public import ParticleLateScoreFamily

/-! # A common majorant for differences of completed founder scores

The squared normalized Euclidean distance satisfies a weighted triangle
bound. The weight 9/8 on the tail is smaller than the reciprocal of
the one-block decay, so the summation is uniform in the last index. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B : ℝ}

/-- Squared empirical norm of the difference of the two observed score vectors. -/
def scoreGap (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j k : ℕ) : ℝ :=
  (∑ a, (totalScore S n j a ω f - totalScore S n k a ω f)^2) / population n

theorem scoreGap_comm (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j k : ℕ) :
    scoreGap S f n ω j k = scoreGap S f n ω k j := by
  unfold scoreGap
  congr 1
  exact Finset.sum_congr rfl fun _ _ => (sub_sq_comm ..)

theorem scoreGap_triangle (f : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j i k : ℕ) :
    scoreGap S f n ω j k ≤ 9 * scoreGap S f n ω j i + 9/8 * scoreGap S f n ω i k := by
  unfold scoreGap
  rw [← mul_div_assoc,← mul_div_assoc,← add_div,Finset.mul_sum,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  rw [← Finset.sum_add_distrib]
  exact Finset.sum_le_sum fun a _ => by
    linear_combination (1/8) * sq_nonneg (8 * (totalScore S n j a ω f -
      totalScore S n i a ω f) - (totalScore S n i a ω f - totalScore S n k a ω f))

private theorem gap_block (bf : ∀ x, |f x| ≤ B) (n l : ℕ) (ω : Noise M.toSamplerData n)
    {j k : ℕ} (hj : completed n l ≤ j) (hjk : j ≤ k) (hk : k ≤ completed n ((l:ℝ)+1)) :
    scoreGap S f n ω j k ≤
      (4*B*exp (-(l:ℝ)))^2 * familyEnvelope S ((l:ℝ)+1) 2 n ω := by
  rw [scoreGap_comm,scoreGap,familyEnvelope,← mul_div_assoc,Finset.mul_sum]
  apply div_le_div_of_nonneg_right _ (by unfold population; positivity)
  refine Finset.sum_le_sum fun a _ => ?_
  have h := pow_le_pow_left₀ (abs_nonneg _) (totalScore_block S bf n l hj hjk hk a ω) 2
  rwa [sq_abs,← mul_assoc,mul_pow] at h

private theorem gap_block_expectation (B : ℝ) {n : ℕ} (hn : 15 ≤ n) (l : ℕ) :
    let X := fun ω => (4*B*exp (-(l:ℝ)))^2 * familyEnvelope S ((l:ℝ)+1) 2 n ω
    Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤
        224 * exp (7/4) * B^2 * exp (-(l:ℝ)/4) := by
  intro X
  have ht : 0 ≤ (l:ℝ)+1 := by positivity
  refine ⟨(familyRecordCount_average_moments S ht 2 n).1.const_mul _,?_⟩
  unfold X familyEnvelope
  rw [integral_const_mul]
  apply (mul_le_mul_of_nonneg_left (family_second_discount S hn ht) (sq_nonneg _)).trans_eq
  have he : exp (-(l:ℝ))^2 * exp (7/4 * ((l:ℝ)+1)) =
      exp (7/4) * exp (-(l:ℝ)/4) := by
    rw [← exp_nat_mul,← exp_add,← exp_add]
    push_cast
    ring_nf
  linear_combination 224 * B^2 * he

/-- Bound both endpoints simultaneously in any finite number of unit
intervals. This estimate holds for every bounded mark, including a mark
chosen after seeing the row. -/
theorem scoreGap_finite {n : ℕ} (hn : 15 ≤ n) (l b : ℕ) (B : ℝ) :
    ∃ X : Noise M.toSamplerData n → ℝ, (∀ ω, 0 ≤ X ω) ∧
      Integrable X (runLaw M.toSamplerData n) ∧
      (∫ ω, X ω ∂runLaw M.toSamplerData n) ≤
        20160 * exp (7/4) * B^2 * exp (-(l:ℝ)/4) ∧
      ∀ ω, ∀ {f : Point d → ℝ}, (∀ x, |f x| ≤ B) → ∀ j k,
        completed n l ≤ j → j ≤ k → k ≤ completed n ((l:ℝ)+b) →
        scoreGap S f n ω j k ≤ X ω := by
  induction b generalizing l with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,integrable_const _,by rw [integral_zero]; positivity,?_⟩
    intro ω f _ j k hj hjk hk
    simp only [Nat.cast_zero,add_zero] at hk
    simp [scoreGap,show j = k by omega]
  | succ b ih =>
    obtain ⟨Y,hnY,hiY,heY,hY⟩ := ih (l+1)
    let X := fun ω => (4*B*exp (-(l:ℝ)))^2 * familyEnvelope S ((l:ℝ)+1) 2 n ω
    obtain ⟨hiX,heX⟩ := gap_block_expectation S B hn l
    have hnX ω : 0 ≤ X ω := mul_nonneg (sq_nonneg _) (familyEnvelope_nonneg ..)
    refine ⟨fun ω => 9 * X ω + 9/8 * Y ω,fun ω =>
      add_nonneg (mul_nonneg (by norm_num) (hnX ω)) (mul_nonneg (by norm_num) (hnY ω)),
      (hiX.const_mul _).add (hiY.const_mul _),?_,?_⟩
    · rw [integral_add (hiX.const_mul _) (hiY.const_mul _),integral_const_mul 9,integral_const_mul (9/8)]
      apply (add_le_add (mul_le_mul_of_nonneg_left heX (by norm_num : (0:ℝ) ≤ 9))
        (mul_le_mul_of_nonneg_left heY (by norm_num : (0:ℝ) ≤ 9/8))).trans
      have he : 5/4 * exp (-((l+1:ℕ):ℝ)/4) ≤ exp (-(l:ℝ)/4) := by
        apply (mul_le_mul_of_nonneg_right (show 5/4 ≤ exp (1/4) by
          linarith [add_one_le_exp (1/4)]) (exp_nonneg _)).trans_eq
        rw [← exp_add,Nat.cast_add_one]
        ring_nf
      linear_combination 18144 * exp (7/4) * B^2 * he
    · intro ω g bg j k hj hjk hk
      rw [show (l:ℝ)+(b+1:ℕ) = ((l+1:ℕ):ℝ)+b by push_cast; ring] at hk
      let m := completed n ((l:ℝ)+1)
      have h₁ : X ω ≤ 9 * X ω := by linarith [hnX ω]
      have h₂ : Y ω ≤ 9/8 * Y ω := by linarith [hnY ω]
      have hm : completed n (l+1 : ℕ) = m := by simp [m]
      by_cases h : m ≤ j
      · apply le_add_of_nonneg_of_le (by linarith [hnX ω])
        exact (hY ω bg j k (hm.trans_le h) hjk hk).trans h₂
      by_cases h' : k ≤ m
      · apply le_add_of_le_of_nonneg _ (by linarith [hnY ω])
        exact (gap_block S bg n l ω hj hjk h').trans h₁
      apply (scoreGap_triangle S g n ω j m k).trans
      exact add_le_add (mul_le_mul_of_nonneg_left
        (gap_block S bg n l ω hj (le_of_not_ge h) le_rfl) (by norm_num))
        (mul_le_mul_of_nonneg_left (hY ω bg m k hm.le (le_of_not_ge h') hk) (by norm_num))

end ParticleReview.Shrinking
