module

public import ParticleTimeMomentLog
public import ParticleTimeHoldLower

/-! # Logarithm tails through the exponential cutoff -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- The cutoff for the lower tail of completed totals also works for
the normalized remainder at the actual strict hit. -/
theorem time_hold_log (hδ : ∀ n, 0 < δ n) (hlog : ∃ a : ℝ, 0 < a ∧ ∀ᶠ u : ℝ in atTop,
    M.prior.real {x | exp (u^2) ≤ |log (M.likelihood x)|} ≤ exp (-a*u)) :
    ∃ c C : ℝ, 0 < c ∧ 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y →
      y ≤ exp (c * (population n)^2) →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 := by
  obtain ⟨c,L,hc,hL,hl⟩ := time_hold_lower M hlog
  let R := fun n y => y ≤ exp (c * (population n)^2)
  have hR : ∀ n {u v : ℝ}, u ≤ v → R n v → R n u := fun _ _ _ huv hv => huv.trans hv
  suffices h : ∃ C : ℝ, 0 < C ∧ ∀ᶠ n in atTop, ∀ y : ℝ, 1 ≤ y → R n y →
      (runLaw M.toSamplerData n).real {ω | y ≤ sqrt (population n) *
        |log (normalizedRemainder M δ n ω) - log M.evidence|} ≤ C / y ^ 3 by
    obtain ⟨C,hC,ht⟩ := h
    exact ⟨c,C,hc,hC,ht⟩
  apply time_log_tail_of_total_upto M R hR hδ
  apply time_log_total_tail_of_lower_upto M R hR hL.le
  filter_upwards [hl] with n hn
  intro z hz hRz
  refine (hn z hz hRz).trans (div_le_div_of_nonneg_right
    (le_mul_of_one_le_left hL.le ?_) (by positivity))
  unfold population
  linarith [Nat.cast_nonneg (α := ℝ) n]

end ParticleReview.Shrinking
