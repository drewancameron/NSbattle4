module

public import ParticleTimeFreeBlock
public import ParticleTimeFreeKernel

/-! # A geometric bound with factorial gains before agreement

The two groups of eligible seeds give one population factorial each.
After agreement every survivor can supply the next tied birth with a
conditional probability bounded below by two to the power minus T.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem free_kernel_half :
    ∃ ε b : ℝ, ε ≤ 1/2 ∧ b ∈ Ioc (0:ℝ) ((1/2:ℝ)^M.T) ∧ FreeKernel M ε b := by
  obtain ⟨ε,b,hε,hb,hk⟩ := time_free_kernel M
  refine ⟨ε,min b ((1/2:ℝ)^M.T),hε.2,⟨lt_min hb.1 (by positivity),min_le_right ..⟩,?_⟩
  intro x z
  obtain ⟨hs,hc,hl⟩ := hk x z
  exact ⟨fun s h => (min_le_left ..).trans (hs s h), fun h => (min_le_left ..).trans (hc h),
    (min_le_left ..).trans hl⟩

/-- A geometric survival estimate for every row and every positive tolerance.
The same constant applies to both phases before agreement. -/
theorem firstHitTime_geometric_factorial :
    ∃ b ∈ Ioc (0:ℝ) 1, ∀ (n : ℕ) {δ : ℝ}, 0 < δ → ∀ j : ℕ,
      let l := n+2+(n+2)+holdLength n δ+1
      (runLaw M.toSamplerData n).real {ω | j*l < stopIndex M.toSamplerData n ω δ} ≤
        (1 - (((n+2).factorial:ℝ)*(b/(2*population n))^(n+2))^2 *
          ((1/2:ℝ)^M.T)^(holdLength n δ) / population n)^j := by
  obtain ⟨ε,b,hε,hb,hk⟩ := free_kernel_half M
  refine ⟨b,⟨hb.1,hb.2.trans (pow_le_one₀ (by norm_num) (by norm_num))⟩,?_⟩
  intro n δ hδ j l
  have h (r : ℕ) := freeBlock_survival M hε hb hk hδ n r _ (holdLength_spec n hδ)
  have hbase := measureReal_nonneg.trans (h 0)
  have h0 : {ω | 0 < stopIndex M.toSamplerData n ω δ} = univ :=
    eq_univ_of_forall fun ω => (stopIndex_spec _ n ω δ (stopExists_of_pos M n ω hδ)).1
  rw [h0,probReal_univ,mul_one] at hbase
  induction j with
  | zero => rw [pow_zero]; exact measureReal_le_one
  | succ j ih =>
    rw [Nat.succ_mul,pow_succ']
    exact (h (j*l)).trans (mul_le_mul_of_nonneg_left ih hbase)

end ParticleReview.Shrinking
