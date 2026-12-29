module

public import ParticleModerateEnvelope
import all ParticleLateScoreGap

/-! # Uniform higher moments for increments of the completed scores

Minkowski keeps the coefficient of the tail equal to 9/8 at every
positive integer moment order. The discounted family estimate decays
fast enough to sum this recursion over any finite extension.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def gapCost (p : ℕ) (B : ℝ) :=
  (4*B)^2 * (8 + ((3*p).factorial:ℝ)) * exp (7/4)

private theorem block_lp (B : ℝ) {n p : ℕ} (hp : 0 < p) (hn : 15 ≤ n) (l : ℕ) :
    let X := fun ω => (4*B*exp (-(l:ℝ)))^2 * familyEnvelope S ((l:ℝ)+1) 2 n ω
    MemLp X p (runLaw M.toSamplerData n) ∧
      lpNorm X p (runLaw M.toSamplerData n) ≤ gapCost p B * exp (-(l:ℝ)/4) := by
  intro X
  obtain ⟨hm,hb⟩ := family_second_lp S hp hn (by positivity : 0 ≤ (l:ℝ)+1)
  refine ⟨hm.const_mul _,?_⟩
  unfold X
  rw [fit_const_mul (sq_nonneg _)]
  apply (mul_le_mul_of_nonneg_left hb (sq_nonneg _)).trans_eq
  have he : exp (-(l:ℝ))^2 * exp (7/4 * ((l:ℝ)+1)) =
      exp (7/4) * exp (-(l:ℝ)/4) := by
    rw [← exp_nat_mul,← exp_add,← exp_add]
    push_cast
    ring_nf
  unfold gapCost
  linear_combination (4*B)^2 * (8 + ((3*p).factorial:ℝ)) * he

theorem scoreGap_finite_lp {n p : ℕ} (hp : 0 < p) (hn : 15 ≤ n) (l b : ℕ) (B : ℝ) :
    ∃ X : Noise M.toSamplerData n → ℝ, (∀ ω, 0 ≤ X ω) ∧
      MemLp X p (runLaw M.toSamplerData n) ∧
      lpNorm X p (runLaw M.toSamplerData n) ≤
        90 * gapCost p B * exp (-(l:ℝ)/4) ∧
      ∀ ω, ∀ {f : Point d → ℝ}, (∀ x, |f x| ≤ B) → ∀ j k,
        completed n l ≤ j → j ≤ k → k ≤ completed n ((l:ℝ)+b) →
        scoreGap S f n ω j k ≤ X ω := by
  induction b generalizing l with
  | zero =>
    refine ⟨fun _ => 0,fun _ => le_rfl,memLp_const _,by
      rw [lpNorm_const (by positivity) (NeZero.ne _),norm_zero,zero_mul]
      unfold gapCost
      positivity,?_⟩
    intro ω f _ j k hj hjk hk
    simp only [Nat.cast_zero,add_zero] at hk
    simp [scoreGap,show j = k by omega]
  | succ b ih =>
    obtain ⟨Y,hnY,hiY,heY,hY⟩ := ih (l+1)
    let X := fun ω => (4*B*exp (-(l:ℝ)))^2 * familyEnvelope S ((l:ℝ)+1) 2 n ω
    obtain ⟨hiX,heX⟩ := block_lp S B hp hn l
    have hnX ω : 0 ≤ X ω := mul_nonneg (sq_nonneg _) (familyEnvelope_nonneg ..)
    refine ⟨fun ω => 9 * X ω + 9/8 * Y ω,fun ω =>
      add_nonneg (mul_nonneg (by norm_num) (hnX ω)) (mul_nonneg (by norm_num) (hnY ω)),
      (hiX.const_mul _).add (hiY.const_mul _),?_,?_⟩
    · refine (lpNorm_add_le (f := fun ω => 9 * X ω) (g := fun ω => 9/8 * Y ω)
        (hiX.const_mul _) (by exact_mod_cast hp)).trans ?_
      rw [fit_const_mul (by norm_num : (0:ℝ) ≤ 9),fit_const_mul (by norm_num : (0:ℝ) ≤ 9/8)]
      apply (add_le_add (mul_le_mul_of_nonneg_left heX (by norm_num : (0:ℝ) ≤ 9))
        (mul_le_mul_of_nonneg_left heY (by norm_num : (0:ℝ) ≤ 9/8))).trans
      have he : 5/4 * exp (-((l+1:ℕ):ℝ)/4) ≤ exp (-(l:ℝ)/4) := by
        apply (mul_le_mul_of_nonneg_right (show 5/4 ≤ exp (1/4) by
          linarith [add_one_le_exp (1/4)]) (exp_nonneg _)).trans_eq
        rw [← exp_add,Nat.cast_add_one]
        ring_nf
      have hc : 0 ≤ gapCost p B := by unfold gapCost; positivity
      linear_combination 81 * gapCost p B * he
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
