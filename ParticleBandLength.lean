module

public import ParticleOccupancyWindow

/-! # Length of the boundary band above the mesh

Write `L = log (1 / δ n)` for a positive tolerance tending to zero. The
number of events `N * L` diverges. A mass sequence `p` with `N * p * L`
convergent has `N * p → 0`. For each fixed `J` the index
`completed n J + (n + 2)` is negligible relative to `N * L` and eventually at
most `⌊N * L⌋₊`. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking

/-- The population times the log inverse tolerance diverges. -/
theorem band_length_large {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => population n * Real.log (1 / δ n)) atTop atTop := by
  have hlog := occupancy_log hδ hd
  refine tendsto_atTop_mono' atTop ?_ hlog
  filter_upwards [hlog.eventually_ge_atTop 0] with n hn
  have hN : 1 ≤ population n := by
    unfold population
    linarith only [n.cast_nonneg (α := ℝ)]
  exact le_mul_of_one_le_left hn hN

/-- A mass with `N * p * L` convergent has `N * p → 0`. -/
theorem band_mass_zero {δ p : ℕ → ℝ} {τ : ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (hτ : Tendsto (fun n => population n * p n * Real.log (1 / δ n)) atTop (𝓝 τ)) :
    Tendsto (fun n => population n * p n) atTop (𝓝 0) := by
  have hlog := occupancy_log hδ hd
  refine (hτ.div_atTop hlog).congr' ?_
  filter_upwards [hlog.eventually_gt_atTop 0] with n hn
  exact mul_div_cancel_right₀ _ hn.ne'

/-- The start index `completed n J + (n + 2)` is negligible relative to `N * L`. -/
theorem band_start_ratio {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (J : ℕ) :
    Tendsto (fun n => (↑(completed n J + (n + 2)) : ℝ) /
      (population n * Real.log (1 / δ n))) atTop (𝓝 0) := by
  have hlog := occupancy_log hδ hd
  have hlim : Tendsto (fun n => ((J : ℝ) + 1) / Real.log (1 / δ n)) atTop (𝓝 0) :=
    tendsto_const_nhds.div_atTop hlog
  refine squeeze_zero' ?_ ?_ hlim
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    have hN : 0 < population n := by unfold population; positivity
    positivity
  · filter_upwards [hlog.eventually_gt_atTop 0] with n hn
    have hN : 0 < population n := by unfold population; positivity
    have hc : (completed n J : ℝ) ≤ population n * J := Nat.floor_le (by positivity)
    have h1 : (↑(completed n J + (n + 2)) : ℝ) ≤ population n * ((J : ℝ) + 1) := by
      push_cast
      unfold population at hc ⊢
      linarith only [hc]
    calc (↑(completed n J + (n + 2)) : ℝ) / (population n * Real.log (1 / δ n))
        ≤ population n * ((J : ℝ) + 1) / (population n * Real.log (1 / δ n)) := by gcongr
      _ = ((J : ℝ) + 1) / Real.log (1 / δ n) := mul_div_mul_left _ _ hN.ne'

/-- Eventually the start index is at most `⌊N * L⌋₊`. -/
theorem band_start_le {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (J : ℕ) :
    ∀ᶠ n in atTop, completed n J + (n + 2) ≤ ⌊population n * Real.log (1 / δ n)⌋₊ := by
  filter_upwards [(band_start_ratio hδ hd J).eventually_lt_const one_pos,
    (occupancy_log hδ hd).eventually_gt_atTop 0] with n h1 hn
  have hN : 0 < population n := by unfold population; positivity
  refine Nat.le_floor ?_
  rw [div_lt_one (by positivity)] at h1
  exact h1.le

end ParticleReview.Shrinking
