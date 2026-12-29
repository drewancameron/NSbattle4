module

public import ParticleOccupancyContinue
public import ParticleOccupancyWindow
import RefreshGaussianRows

/-! # Deterministic windows for arrival near the physical stop

The comparison prefix ends one unit of log-mass time before the inverse
tolerance clock. The upper comparison costs a fixed additional number of
population sweeps and fails with arbitrarily high polynomial decay. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- Prefix ending one population sweep before the inverse tolerance clock. -/
def bandPre (n : ℕ) (δ : ℝ) := completed n (log (1 / δ) - 1)

theorem bandPre_eq (n : ℕ) (δ : ℝ) :
    bandPre n δ = ⌊population n * log (1 / δ)⌋₊ - (n+2) := by
  rw [bandPre,completed,mul_sub,mul_one,← Nat.floor_sub_natCast]
  simp [population]

theorem band_pre_le_stop (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    ∀ᶠ n in atTop, ∀ ω, bandPre n (δ n) ≤ stopIndex M.toSamplerData n ω (δ n) := by
  filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 1] with n hn ω
  have he : δ n < r (log (1 / δ n) - 1) := by
    rw [r,← Real.log_lt_iff_lt_exp (hδ n),one_div,log_inv]
    linarith
  simpa only [bandPre,index,PositivePayoff.likelihood_index,RefreshSchedule.gaussian_stopIndex]
    using (completed_lt_index (.gaussian M) (hδ n) (sub_nonneg.mpr hn) he n ω).le

/-- A deterministic upper endpoint for the first strict hit. -/
def bandPost (n : ℕ) (δ : ℝ) :=
  completed n (log (1 / δ) + (1 + |log M.evidence|))

theorem band_window_length (n : ℕ) (ρ : ℝ) (hL : 1 ≤ log (1 / ρ)) :
    bandPre n ρ ≤ bandPost M n ρ ∧
    ((bandPost M n ρ - bandPre n ρ : ℕ) : ℝ) ≤
      (3 + |log M.evidence|) * population n := by
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hl : bandPre n ρ ≤ bandPost M n ρ :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left (by linarith only [abs_nonneg (log M.evidence)] :
      log (1 / ρ) - 1 ≤ log (1 / ρ) + (1 + |log M.evidence|)) hp.le)
  refine ⟨hl,?_⟩
  rw [Nat.cast_sub hl]
  have hj : population n * (log (1 / ρ) - 1) < (bandPre n ρ : ℝ) + 1 :=
    Nat.lt_floor_add_one _
  have hk : (bandPost M n ρ : ℝ) ≤ population n * (log (1 / ρ) + (1 + |log M.evidence|)) :=
    Nat.floor_le (mul_nonneg hp.le (add_nonneg (zero_le_one.trans hL) (by positivity)))
  linarith only [hj,hk,hN]

theorem band_post_bound (p : ℕ) (hp : 0 < p) :
    ∃ η C : ℝ, 0 < η ∧ 0 ≤ C ∧ ∀ᶠ n in atTop, ∀ {ρ : ℝ}, 0 < ρ → ρ < η →
      (runLaw M.toSamplerData n).real {ω | bandPost M n ρ <
        stopIndex M.toSamplerData n ω ρ} ≤ C / sqrt (population n)^p := by
  let S := RefreshSchedule.gaussian M
  obtain ⟨η,hη,h⟩ := uniform_bound S (RefreshSchedule.gaussian_reversible M) one_pos
  obtain ⟨C,hC,hc⟩ := h p hp
  refine ⟨η,C,hη,hC,?_⟩
  filter_upwards [hc] with n hn
  intro ρ hρ hsmall
  refine (measureReal_mono ?_).trans hn
  intro ω hω
  refine ⟨ρ,hρ,hsmall,Or.inr (Or.inl ?_)⟩
  rw [show S.stopIndex n ω ρ = _ from RefreshSchedule.gaussian_stopIndex M n ω ρ]
  have hN : 0 < population n := by unfold population; positivity
  have ht : log (1 / ρ) + (1 + |log M.evidence|) <
      (stopIndex M.toSamplerData n ω ρ : ℝ) / population n :=
    lt_of_not_ge fun hle => (not_lt.mpr (Nat.le_floor ((div_le_iff₀' hN).mp hle))) hω
  rw [one_div,log_inv] at ht
  exact le_trans (by linarith only [ht,neg_le_abs (log M.evidence)]) (le_abs_self _)

end ParticleReview.Shrinking
