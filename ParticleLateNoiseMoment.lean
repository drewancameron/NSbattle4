module

public import ParticleLateNoise

/-! # Orthogonality of the discounted late births

The prediction given the deletion order centres the innovation also
given the completed history. The sum of the squared discounts is
bounded uniformly over every future terminal event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {f : Point d → ℝ} {B : ℝ}

private theorem discounted_mark (bf : ∀ x, |f x| ≤ B) (n i : ℕ) (x : Point d) :
    |r (((i+1:ℕ):ℝ) / population n) * f x| ≤ remainingWeight n (i+1) * B := by
  have h : r (((i+1:ℕ):ℝ) / population n) = remainingWeight n (i+1) := by
    rw [r,remainingWeight,population,neg_div]
  rw [h,abs_mul,abs_of_pos (show 0 < remainingWeight n (i+1) from Real.exp_pos _)]
  exact mul_le_mul_of_nonneg_left (bf x) (Real.exp_pos _).le

theorem lateNoise_martingale (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (n j : ℕ) :
    Martingale (lateNoise S f n j) (completedFiltration M.toSamplerData n)
      (runLaw M.toSamplerData n) := by
  let g := fun i x => r (((i+1:ℕ):ℝ) / population n) * f x
  have hg i : Measurable (g i) := hf.const_mul _
  have bg i : ∃ C, ∀ x, |g i x| ≤ C := ⟨_,discounted_mark bf n i⟩
  let X := fun k ω => ∑ i ∈ Finset.Ico j k, S.birthInnovation n i (g i) ω
  have hX : Martingale X (completedFiltration M.toSamplerData n) (runLaw M.toSamplerData n) := by
    apply martingale_of_condExp_sub_eq_zero_nat
    · intro k
      exact Finset.stronglyMeasurable_fun_sum _ fun i hi =>
        ((S.measurable_birthInnovation_completed n i _ (hg i) (bg i)).mono
          ((completedFiltration M.toSamplerData n).mono (Finset.mem_Ico.mp hi).2)
          le_rfl).stronglyMeasurable
    · intro k
      exact integrable_finsetSum _ fun i _ => S.integrable_birthInnovation n i _ (hg i) (bg i)
    · intro k
      rcases le_or_gt j k with h|h
      · have he : X (k+1) - X k = S.birthInnovation n k (g k) := by
          ext ω
          simp only [X,Pi.sub_apply,Finset.sum_Ico_succ_top h,add_sub_cancel_left]
        rw [he]
        exact S.condExp_birthInnovation_completed n k _ (hg k) (bg k)
      · have he : X (k+1) - X k = 0 := by
          ext ω
          simp [X,Finset.Ico_eq_empty_of_le (Nat.succ_le_of_lt h),Finset.Ico_eq_empty_of_le h.le]
        rw [he,condExp_zero]
  have he : lateNoise S f n j = (Real.sqrt (population n))⁻¹ • X := by
    funext k ω
    exact div_eq_inv_mul _ _
  rw [he]
  exact hX.smul _

/-- A deterministic row bound suffices to take the supremum through
the entire countable run. Only the second moment will be row-uniform. -/
theorem abs_lateNoise_le (bf : ∀ x, |f x| ≤ B)
    (n j k : ℕ) (ω : Noise M.toSamplerData n) :
    |lateNoise S f n j k ω| ≤
      remainingWeight n j * (population n * (2*B)) / Real.sqrt (population n) := by
  have hB := (abs_nonneg _).trans (bf 0)
  have hN : 0 < population n := by unfold population; positivity
  rw [lateNoise,abs_div,abs_of_nonneg (Real.sqrt_nonneg _)]
  apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
  apply (Finset.abs_sum_le_sum_abs ..).trans
  calc
    _ ≤ ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * (population n * (2*B)) := by
      refine Finset.sum_le_sum fun i _ => (S.abs_birthInnovation_le n i _
        (discounted_mark bf n i) ω).trans ?_
      exact (mul_le_mul_of_nonneg_left (mul_le_mul_of_nonneg_right
        (remainingWeight_succ_le_width n i) hB) (by norm_num : (0:ℝ) ≤ 2)).trans_eq (by ring)
    _ ≤ _ := by
      rw [← Finset.sum_mul]
      exact mul_le_mul_of_nonneg_right (eventWeight_Ico_le n j k) (by positivity)

theorem integral_lateNoise_sq_le (hf : Measurable f) (bf : ∀ x, |f x| ≤ B) (n j k : ℕ) :
    (∫ ω, lateNoise S f n j k ω ^ 2 ∂runLaw M.toSamplerData n) ≤
      (B * remainingWeight n j)^2 := by
  let μ := runLaw M.toSamplerData n
  let g := fun i x => r (((i+1:ℕ):ℝ) / population n) * f x
  have hg i : Measurable (g i) := hf.const_mul _
  have bg i : ∃ C, ∀ x, |g i x| ≤ C := ⟨_,discounted_mark bf n i⟩
  let V := fun i => S.birthPredictableCov n i (g i) (g i)
  have hi i : Integrable (V i) μ :=
    integrable_condExp.congr (S.condExp_birthInnovation_mul n i _ _ (hg i) (hg i) (bg i) (bg i))
  have hN : 0 < population n := by unfold population; positivity
  have hw : 0 ≤ remainingWeight n j := (Real.exp_pos _).le
  simp only [lateNoise,div_pow,Real.sq_sqrt hN.le]
  rw [integral_div,div_le_iff₀ hN]
  conv_lhs => enter [2,ω]; rw [sq]
  rw [S.integral_birthInnovation_sum_mul n _ g g hg hg bg bg]
  let D := remainingWeight n j * B^2 * population n
  calc
    _ ≤ ∫ _ : Noise M.toSamplerData n, ∑ i ∈ Finset.Ico j k, eventWeight n (i+1) * D ∂μ := by
      apply integral_mono (integrable_finsetSum _ fun i _ => hi i) (integrable_const _)
      intro ω
      apply Finset.sum_le_sum
      intro i hi
      have hs := S.abs_survivorRefreshMean_le (S.live n ω i) (ω.2 i).1 (f := g i * g i)
        (C := (remainingWeight n (i+1) * B)^2) (fun x => by
          rw [Pi.mul_apply,abs_mul,sq]
          exact mul_self_le_mul_self (abs_nonneg _) (discounted_mark bf n i x))
      have hv : remainingWeight n (i+1) ≤ remainingWeight n j :=
        Real.exp_le_exp.mpr (div_le_div_of_nonneg_right
          (neg_le_neg (Nat.cast_le.mpr ((Finset.mem_Ico.mp hi).1.trans (Nat.le_succ _))))
          (by positivity))
      have hp : 0 ≤ remainingWeight n (i+1) := (Real.exp_pos _).le
      refine ((sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans hs)).trans ?_
      rw [mul_pow,sq (remainingWeight n (i+1))]
      exact (mul_le_mul_of_nonneg_right (mul_le_mul hv (remainingWeight_succ_le_width n i) hp hw)
        (sq_nonneg B)).trans_eq (by unfold D; ring)
    _ ≤ _ := by
      rw [integral_const,probReal_univ,one_smul,← Finset.sum_mul]
      exact (mul_le_mul_of_nonneg_right (eventWeight_Ico_le n j k)
        (show 0 ≤ D by unfold D; positivity)).trans_eq (by unfold D; ring)

end ParticleReview.Shrinking
