module

public import ParticleRareStopped

/-! # Conditional freezing for the fixed Gaussian sampler

First enter the region with maximum mass at most exp(-b). Conditional on
ever entering, the expected number of accepted attempts in the next m
births is at most C T m exp(-b). This says nothing about the probability
of entry or the time to a common ancestor. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.Rare
variable {d : ℕ} (M : Model d)

/-- The event of a positive count is measured only on paths that enter. -/
def anyAfter (n : ℕ) (b : ℝ) (m : ℕ) : ℝ :=
  (runLaw M.toSamplerData n).real
      (reached M n b ∩ {ω | stoppedCount M n (first M n b) m ω ≠ 0}) /
    (runLaw M.toSamplerData n).real (reached M n b)

theorem after_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n b, 1 ≤ b → ∀ m : ℕ,
      let E := (∫ ω in reached M n b, stoppedCount M n (first M n b) m ω
        ∂runLaw M.toSamplerData n) / (runLaw M.toSamplerData n).real (reached M n b)
      anyAfter M n b m ≤ E ∧ E ≤ C * M.T * (m * r b) := by
  obtain ⟨C,hC,h⟩ := stoppedCount_bound M
  refine ⟨C,hC,fun n b hb m => ?_⟩
  have hpos := reached_pos M n b
  refine ⟨div_le_div_of_nonneg_right
    (any_le_count M n _ (measurable_first M n b) m (reached M n b)) hpos.le, ?_⟩
  apply (div_le_iff₀ hpos).mpr
  exact (h b hb n m _ (measurable_first M n b) _ (first_known M n b)
    (first_le M n b)).trans_eq (by ring)

/-- Conditional on entry, no proposal passes both tests with probability
tending to one whenever the observation length times the mass tends to zero. -/
theorem no_acceptance_limit {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hb : ∀ᶠ n in atTop, 1 ≤ b n)
    (hm : Tendsto (fun n => (m n:ℝ) * r (b n)) atTop (𝓝 0)) :
    Tendsto (fun n =>
      (runLaw M.toSamplerData n).real (reached M n (b n) ∩
        {ω | stoppedCount M n (first M n (b n)) (m n) ω = 0}) /
      (runLaw M.toSamplerData n).real (reached M n (b n))) atTop (𝓝 1) := by
  obtain ⟨C,_,h⟩ := after_bound M
  have ht : Tendsto (fun n => anyAfter M n (b n) (m n)) atTop (𝓝 0) := by
    refine squeeze_zero' (Eventually.of_forall fun n =>
      div_nonneg measureReal_nonneg measureReal_nonneg) ?_
      (by simpa only [mul_zero] using hm.const_mul (C * M.T))
    filter_upwards [hb] with n hn
    exact (h n _ hn (m n)).1.trans (h n _ hn (m n)).2
  apply (show Tendsto (fun n => 1 - anyAfter M n (b n) (m n)) atTop (𝓝 1) by
    simpa using ht.const_sub 1).congr
  intro n
  let A := reached M n (b n)
  let B := {ω | stoppedCount M n (first M n (b n)) (m n) ω ≠ 0}
  have hB : MeasurableSet B := (measurableSet_eq_fun
    (measurable_stoppedCount M n _ (measurable_first M n _) _) measurable_const).compl
  let μ := runLaw M.toSamplerData n
  have hsum := measureReal_inter_add_sdiff (μ := μ) (s := A) hB
  have he : A \ B = A ∩ {ω | stoppedCount M n (first M n (b n)) (m n) ω = 0} := by
    ext; simp [B]
  rw [he] at hsum
  exact sub_eq_iff_eq_add.mpr (by
    rw [anyAfter, ← add_div, add_comm, hsum, div_self (reached_pos M n (b n)).ne'])

/-- M2 for any window of order at most N, with no constraint on the entry
index. Even a very small positive entry probability is allowed. -/
theorem linear_window_limit {b : ℕ → ℝ} {m : ℕ → ℕ}
    (hb : Tendsto (fun n => population n * r (b n)) atTop (𝓝 0))
    (hm : ∃ D : ℝ, ∀ᶠ n in atTop, (m n : ℝ) ≤ D * population n) :
    Tendsto (fun n =>
      (runLaw M.toSamplerData n).real (reached M n (b n) ∩
        {ω | stoppedCount M n (first M n (b n)) (m n) ω = 0}) /
      (runLaw M.toSamplerData n).real (reached M n (b n))) atTop (𝓝 1) := by
  obtain ⟨D,hD⟩ := hm
  apply no_acceptance_limit
  · filter_upwards [hb.eventually (gt_mem_nhds (show 0 < r 1 from Real.exp_pos _))] with n hn
    have hlt : r (b n) < r 1 := lt_of_le_of_lt
      (le_mul_of_one_le_left (Real.exp_pos _).le (show 1 ≤ population n by
        unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])) hn
    exact (neg_lt_neg_iff.mp (Real.exp_lt_exp.mp hlt)).le
  · refine squeeze_zero' (Eventually.of_forall fun n =>
      mul_nonneg (Nat.cast_nonneg _) (Real.exp_pos _).le) ?_
      (by simpa only [mul_zero] using hb.const_mul D)
    filter_upwards [hD] with n hn
    exact (mul_le_mul_of_nonneg_right hn (Real.exp_pos _).le).trans_eq (mul_assoc _ _ _)

end ParticleReview.Rare
