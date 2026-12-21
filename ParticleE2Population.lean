module

public import ParticleClearance
public import RefreshGaussianRows
import RefreshBackwardGaussian
import MovingCutTimeModulus
import ClockLogTails
import EvidenceInference
import Solution

/-! # E2. The population limit at a fixed level

The current clock is sampled after exactly ⌊Nb⌋ events. The clearance and
survival reports use the first strict hit with a deterministic cap H > b.
All three limits use the physical population and the original row law. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview

variable {d : ℕ} (M : Model d) {b H : ℝ}

/-- The original-scale covariance statement for the current log clock,
including the initial level. -/
theorem rareClock_population (hb : 0 ≤ b) :
    Tendsto (fun n => population n * covariance
      (fun ω => -Real.log (currentMass M n ω (completed n b)))
      (fun ω => -Real.log (currentMass M n ω (completed n b)))
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)))) := by
  obtain ⟨_,_,_,_,_,hobs,_⟩ := generalJointCLT M (scalarEvidenceTests M) b hb
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [hobs.covariance ε hε] with n hn
  have hL := (currentClock_terminal_moment_order M n 2 (by decide) hb).1
  norm_num only [Nat.cast_ofNat] at hL
  rw [Real.dist_eq,covariance_eq_sub hL hL]
  exact hn ⟨b,hb,le_rfl⟩ ⟨b,hb,le_rfl⟩ .currentClock .currentClock

private theorem rare_cov_gaussian (b : ℝ) :
    refreshXiCov M (RefreshSchedule.gaussian M).moves
      b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)) =
    xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)) := by
  obtain ⟨hm,hf⟩ := movingCut_test_bound M measurable_const
    (fun _ : Point d => show |(1:ℝ)| ≤ 1 by norm_num) (r b)
  rw [RefreshSchedule.gaussian_moves]
  exact refreshXiCov_gaussian_eq_xiCov M _ _ _ _ hm hm hf hf

/-- The scaled variance of capped strict clearance on the Gaussian schedule. -/
theorem rareHit_population (hb : b ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (hitTime (.gaussian M) H b n)
      (hitTime (.gaussian M) H b n) (runLaw M.toSamplerData n)) atTop
      (𝓝 (xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)))) := by
  rw [← rare_cov_gaussian M b]
  exact hitTime_covariance _ (RefreshSchedule.gaussian_reversible M) hb hb

/-- The product survival estimator's row variance, normalized by the square
of the true survival probability at this fixed level. -/
theorem rareSurvival_population (hb : b ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (survival (.gaussian M) H b n)
      (survival (.gaussian M) H b n) (runLaw M.toSamplerData n) / (r b)^2) atTop
      (𝓝 (xiCov M b (cutTest M (r b) (fun _ => 1)) b (cutTest M (r b) (fun _ => 1)))) := by
  have ht := (survival_covariance _ (RefreshSchedule.gaussian_reversible M) hb hb).div_const
    ((r b)^2)
  rw [rare_cov_gaussian M b, ← sq, mul_div_cancel_left₀ _ (pow_ne_zero 2
    (show r b ≠ 0 from (Real.exp_pos _).ne'))] at ht
  exact ht

end ParticleReview
