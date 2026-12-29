module

public import ParticleModerateModeMiss
public import ParticleModerateModeEntry
import all ParticleLateRareHit
import ParticleHitBound
import RefreshGaussianRows
import ParticlePayoffScalar
import StoppedPathDelta

/-! # Time windows for occupancy at and below the population mesh

For the original Gaussian row and any positive tolerance tending to zero,
the first strict evidence stop lies between `completed n (L - c)` and
`completed n (2 * L)` with probability tending to one, where
`L = log (1 / δ n)` and `c` is any real above the log evidence. It is
always at least `completed n (L / 2)` once the tolerance is below `r 12`.
At `completed n 2` the live cloud is inside the strict cut of mass `r 1`
with probability tending to one. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The log inverse tolerance diverges. -/
theorem occupancy_log {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => log (1 / δ n)) atTop atTop :=
  tendsto_atTop.2 fun b => by
    filter_upwards [hd.eventually_lt_const (exp_pos (-b))] with n hn
    rw [one_div,log_inv]
    have hx := log_le_log (hδ n) hn.le
    rw [log_exp] at hx
    linarith only [hx]

/-- Deterministic window. For a tolerance below `r 12` the stop on every stream comes after
`completed n (L / 2)`, which leaves at least `N * L / 4` events after `completed n 2`. -/
theorem occupancy_window (n : ℕ) {δ : ℝ} (hδ : 0 < δ) (hd : δ < r 12) :
    completed n 2 ≤ completed n (log (1 / δ) / 2) ∧
      population n * log (1 / δ) / 4 ≤
        (completed n (log (1 / δ) / 2) : ℝ) - completed n 2 ∧
      ∀ ω, completed n (log (1 / δ) / 2) ≤ stopIndex M.toSamplerData n ω δ :=
  rare_time_window M n hδ hd

/-- The stop comes by `completed n (2 * L)` with probability tending to one. -/
theorem occupancy_late {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      completed n (2 * log (1 / δ n)) < stopIndex M.toSamplerData n ω (δ n)}) atTop (𝓝 0) := by
  choose t hpos he _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (he n)
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd hpos hg
    zero_lt_one
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  have hc := centre_log M hδ hd hpos hg
  have hlog := occupancy_log hδ hd
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [hc.eventually_lt_const (lt_add_one _),
    hlog.eventually (eventually_ge_atTop (-log M.evidence+2))] with n ht hv
  refine measureReal_mono ?_
  intro ω hω
  by_contra hnot
  have hx : |(stopIndex M.toSamplerData n ω (δ n) : ℝ) / population n - t n| < 1 :=
    lt_of_not_ge fun hi => hnot (Or.inl hi)
  have hu' : stopIndex M.toSamplerData n ω (δ n) ≤ completed n (2 * log (1 / δ n)) := by
    apply Nat.le_floor
    rw [← div_le_iff₀' (show 0 < population n by unfold population; positivity)]
    rw [one_div,log_inv] at hv ⊢
    linarith only [hv,ht,(abs_lt.mp hx).2]
  exact (not_lt.mpr hu') hω

/-- The stop comes after `completed n (L - c)` with probability tending to one for every
real `c` above the log evidence. -/
theorem occupancy_early {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {c : ℝ} (hc : log M.evidence < c) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      stopIndex M.toSamplerData n ω (δ n) ≤ completed n (log (1 / δ n) - c)}) atTop (𝓝 0) := by
  choose t hpos he _ using fun n => exists_unique_evidenceCrossing M (hδ n)
  have hg (n) := (likelihood_gap_eq M _ _).mpr (he n)
  have hε : 0 < (c - log M.evidence) / 2 := by linarith only [hc]
  have hu := crossing_lln (.gaussian M) (RefreshSchedule.gaussian_reversible M) hδ hd hpos hg hε
  simp only [RefreshSchedule.gaussian_stopIndex] at hu
  have hcl := centre_log M hδ hd hpos hg
  have hlog := occupancy_log hδ hd
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) ?_ hu
  filter_upwards [hcl.eventually_const_lt
      (show -log M.evidence - (c - log M.evidence) / 2 < -log M.evidence by linarith only [hε]),
    hlog.eventually (eventually_ge_atTop c)] with n ht hv
  refine measureReal_mono ?_
  intro ω hω
  refine Or.inl ?_
  have hN : 0 < population n := by unfold population; positivity
  have hk : (stopIndex M.toSamplerData n ω (δ n) : ℝ) ≤
      population n * (log (1 / δ n) - c) :=
    (Nat.cast_le.mpr hω).trans (Nat.floor_le (mul_nonneg hN.le (sub_nonneg.mpr hv)))
  have hq : (stopIndex M.toSamplerData n ω (δ n) : ℝ) / population n ≤
      log (1 / δ n) - c := by
    rw [div_le_iff₀' hN]
    exact hk
  rw [one_div,log_inv] at hq
  rw [le_abs]
  right
  linarith only [hq,ht]

/-- The whole stop window `(completed n (L - c), completed n (2 * L)]` in one statement. -/
theorem occupancy_stop_window {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    {c : ℝ} (hc : log M.evidence < c) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      ¬ (completed n (log (1 / δ n) - c) < stopIndex M.toSamplerData n ω (δ n) ∧
        stopIndex M.toSamplerData n ω (δ n) ≤ completed n (2 * log (1 / δ n)))})
      atTop (𝓝 0) := by
  have h := (occupancy_early M hδ hd hc).add (occupancy_late M hδ hd)
  rw [add_zero] at h
  refine squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall fun n => ?_) h
  refine (measureReal_mono ?_).trans (measureReal_union_le ..)
  intro ω hω
  by_contra hnot
  exact hω ⟨not_le.mp fun hi => hnot (Or.inl hi),not_lt.mp fun hi => hnot (Or.inr hi)⟩

/-- At `completed n 2` the live cloud is inside the strict cut of mass `r 1` with
probability tending to one. -/
theorem occupancy_compact :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      r 1 ≤ currentMass M n ω (completed n 2)}) atTop (𝓝 0) := by
  obtain ⟨C,_,hb⟩ := hit_failure_bound (RefreshSchedule.gaussian M)
    (RefreshSchedule.gaussian_reversible M) zero_le_one (by norm_num : (1:ℝ) < 2) 1 one_pos
  simp only [pow_one,RefreshSchedule.gaussian_currentMass] at hb
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  exact squeeze_zero' (.of_forall fun _ => measureReal_nonneg) (.of_forall hb)
    ((Real.tendsto_sqrt_atTop.comp hN).const_div_atTop C)

end ParticleReview.Shrinking
