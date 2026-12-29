module

public import ParticleShrinkingLaw

/-! # Logarithmic windows and the random horizon at small tolerances

A deterministic exponential error divided by the square root of the
population vanishes up to a specified multiple of log population.
For each deterministic positive floor the clock bound covers all
tolerances from that floor up to a fixed small cutoff simultaneously. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- The coefficient is strict. No monotonicity of the horizon is needed. -/
theorem exp_horizon_log {a c : ℝ} (ha : 0 < a) (hc : c < 1 / (2 * a))
    {H : ℕ → ℝ} (hH : ∀ᶠ n in atTop, H n ≤ c * log (population n)) :
    Tendsto (fun n => exp (a * H n) / sqrt (population n)) atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hgap : 0 < 1/2 - a*c := by linarith only [(lt_div_iff₀ (by positivity)).mp hc]
  have hh := tendsto_exp_neg_atTop_nhds_zero.comp
    ((tendsto_log_atTop.comp hN).const_mul_atTop hgap)
  apply squeeze_zero' (Eventually.of_forall fun n => by positivity) _ hh
  filter_upwards [hH] with n hn
  change exp (a * H n) / sqrt (population n) ≤ exp (-((1/2 - a*c) * log (population n)))
  have h : 0 < population n := by unfold population; positivity
  rw [show sqrt (population n) = exp (log (population n) / 2) by rw [exp_half, exp_log h],
    ← exp_sub, exp_le_exp]
  linarith only [mul_le_mul_of_nonneg_left hn ha.le]

/-- A single exceptional set for every tolerance above an arbitrary
positive lower bound. The upper endpoint η is independent of p. -/
theorem horizon_stop_bound (S : RefreshSchedule M) (hrev : S.Reversible) :
    ∃ η : ℝ, 0 < η ∧ η ≤ 1 ∧ ∀ p : ℕ, 0 < p → ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
      ∀ δ : ℝ, 0 < δ →
      (runLaw M.toSamplerData n).real {ω | ∃ ρ : ℝ, δ ≤ ρ ∧ ρ < η ∧
        1 + |log M.evidence| - log δ < (S.stopIndex n ω ρ : ℝ) / population n} ≤
      C / sqrt (population n)^p := by
  obtain ⟨η,hη,hu⟩ := uniform_bound S hrev one_pos
  refine ⟨min η 1,lt_min hη one_pos,min_le_right _ _,fun p hp => ?_⟩
  obtain ⟨C,hC,hh⟩ := hu p hp
  refine ⟨C,hC,?_⟩
  filter_upwards [hh] with n hn
  intro δ hδ
  refine le_trans (measureReal_mono ?_) hn
  rintro ω ⟨ρ,hρ,hs,ht⟩
  refine ⟨ρ,hδ.trans_le hρ,(lt_min_iff.mp hs).1,Or.inr (Or.inl ?_)⟩
  apply le_trans _ (le_abs_self _)
  linarith only [ht,log_le_log hδ hρ,neg_le_abs (log M.evidence)]

end ParticleReview.Shrinking
