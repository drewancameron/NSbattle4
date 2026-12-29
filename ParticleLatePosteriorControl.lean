module

public import ParticleLatePosteriorGram
import all ParticleLateScoreStep

/-! # Bounds for the ratio score on every input stream

Each discounted birth contributes at most its right-end weight. These
weights sum to at most the population. The estimate for the variance
of the posterior contrast therefore needs only a second inverse power
of the completed evidence, independently of the time of the report. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {f : Point d → ℝ} {B : ℝ}

theorem totalScore_all (S : RefreshSchedule M) (bf : ∀ x, |f x| ≤ B)
    (n k : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    |totalScore S n k a ω f| ≤ 8*B*population n := by
  have hB := (abs_nonneg _).trans (bf 0)
  let U := fun i => familyTotal S n i a ω (fun _ => 1)
  have h : |totalScore S n k a ω f| + 2*B*U k ≤
      4*B * (1 + population n * (1 - remainingWeight n k)) := by
    induction k with
    | zero =>
      simp only [U,totalScore_zero,familyTotal_zero,remainingWeight,Nat.cast_zero,
        neg_zero,zero_div,Real.exp_zero]
      linarith only [(abs_sub ..).trans (add_le_add (bf (ω.1 a)) (abs_liveMean S bf n ω 0))]
    | succ k ih =>
      have hw := (mul_le_of_le_one_right
        (show 0 ≤ remainingWeight n (k+1) from (Real.exp_pos _).le)
        (familyIncrement_bounds S n k a ω).2).trans (remainingWeight_succ_le_width n k)
      rw [eventWeight,Nat.add_sub_cancel] at hw
      have hu := (abs_sub_abs_le_abs_sub (totalScore S n (k+1) a ω f)
        (totalScore S n k a ω f)).trans (discounted_step S bf n k a ω)
      unfold U at ih ⊢
      linear_combination ih + hu + 4*B*hw
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hU : 0 ≤ U k := by
    have hl := unit_drop S n (Nat.zero_le k) a ω
    simpa [U,familyTotal_zero,remainingWeight,familyRecordCount] using hl
  have hw : 0 ≤ remainingWeight n k := (Real.exp_pos _).le
  have hp : 0 ≤ population n := zero_le_one.trans hN
  linear_combination h + 2*B*hU + 4*B*hN + 4*B*population n*hw

variable (M)

theorem posterior_score_representation (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    let z := gridTotal (.gaussian M) M.likelihood n ω k
    ∃ g : Point d → ℝ, (∀ x, |g x| ≤ 2*B / z) ∧
      gridPosteriorVariance M f n ω k = lateCov (.gaussian M) g g n ω k k := by
  intro z
  let S := RefreshSchedule.gaussian M
  let p := gridPosterior S f n ω k
  let g x := z⁻¹ * (M.likelihood x * f x) + (-p/z) * M.likelihood x
  have hz : 0 < z := gridTotal_likelihood_pos S n ω k
  refine ⟨g,fun x => ?_,?_⟩
  · rw [show g x = M.likelihood x * (f x - p) / z by unfold g; ring,
      abs_div,abs_of_pos hz,abs_mul,abs_of_pos (M.likelihood_pos _)]
    apply div_le_div_of_nonneg_right _ hz.le
    exact (mul_le_of_le_one_left (abs_nonneg _) (M.likelihood_le_one _)).trans
      ((abs_sub ..).trans ((add_le_add (bf x) (abs_gridPosterior S bf n ω k)).trans_eq
        (two_mul _).symm))
  · have he i : gridPosteriorScore M f n ω k i = totalScore S n k i ω g := by
      rw [gridPosteriorScore,show g = _ from rfl,totalScore_linear_pair]
      unfold p z S
      ring
    simp only [gridPosteriorVariance,lateCov,he,S,sq]

theorem gridPosteriorVariance_bound (bf : ∀ x, |f x| ≤ B)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    gridPosteriorVariance M f n ω k ≤
      (16*B*population n)^2 * (gridTotal (.gaussian M) M.likelihood n ω k)⁻¹^2 := by
  obtain ⟨g,bg,he⟩ := posterior_score_representation M bf n ω k
  let z := gridTotal (.gaussian M) M.likelihood n ω k
  have hN : 0 < population n := by unfold population; positivity
  rw [he,lateCov]
  refine (div_le_div_of_nonneg_right (Finset.sum_le_sum (s := Finset.univ)
    fun (i : Label n) _ => show totalScore (.gaussian M) n k i ω g *
      totalScore (.gaussian M) n k i ω g ≤ (8*(2*B/z)*population n)^2 from by
        rw [← sq,← sq_abs]
        exact pow_le_pow_left₀ (abs_nonneg _)
          (totalScore_all (.gaussian M) bg n k i ω) _) hN.le).trans_eq ?_
  rw [Finset.sum_const,Finset.card_univ,nsmul_eq_mul,
    show (Fintype.card (Label n) : ℝ) = population n by simp [Label,population],
    mul_div_cancel_left₀ _ hN.ne']
  unfold z
  ring

end ParticleReview.Shrinking
