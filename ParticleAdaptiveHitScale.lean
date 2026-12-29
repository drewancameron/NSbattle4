module

public import ParticleAdaptiveReportLaw
public import ParticleAdaptiveBackwardScale

/-! # Capped strict clearance and relative survival variance

The limit in population is taken at fixed levels. The time report has
the opposite sign from a physical log clock. Both its variance and the
relative survival variance recover the same oracle backward calculation. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} {H b t c C : ℝ}
    (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)

def survival (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1 - 1 / population n) ^ S.hit H b n ω

private def unitReport (d : ℕ) (hb : b ∈ Ico 0 H) (i : Fin 4) : AdaptiveReport d H :=
  .threshold b hb (fun _ => 1) measurable_const ⟨1,fun _ => abs_one.le⟩ i

include hc hcC hS

theorem report_covariance (q q' : AdaptiveReport d H) :
    Tendsto (fun n => population n * covariance (S.reportStatistic q n) (S.reportStatistic q' n)
      (runLaw M.toSamplerData n)) atTop (𝓝 (q.cov M c C κ q')) := by
  have hH := q.time.2.1.trans q.time.2.2
  obtain ⟨_,_,both⟩ := commonGaussianReportLaw_with_moments M hc hcC κ hH ![q,q']
  exact (both S hS).scale.covariance 0 1

theorem hitTime_covariance (hb : b ∈ Ico 0 H) (ht : t ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (S.hitTime H b n) (S.hitTime H t n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (oracleXiCov M c C κ b (cutTest M (r b) (fun _ => 1))
        t (cutTest M (r t) (fun _ => 1)))) := by
  have h := S.report_covariance κ hc hcC hS (unitReport d hb 0) (unitReport d ht 0)
  simp only [AdaptiveReport.cov,physicalCov] at h
  change Tendsto _ _ (𝓝 ((-1 : ℝ) * -1 * (1 * 1 * _))) at h
  simp only [neg_mul_neg,one_mul] at h
  exact h

theorem survival_covariance (hb : b ∈ Ico 0 H) (ht : t ∈ Ico 0 H) :
    Tendsto (fun n => population n * covariance (S.survival H b n) (S.survival H t n)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (r b * r t * oracleXiCov M c C κ b (cutTest M (r b) (fun _ => 1))
        t (cutTest M (r t) (fun _ => 1)))) := by
  have h := S.report_covariance κ hc hcC hS (unitReport d hb 1) (unitReport d ht 1)
  simp only [AdaptiveReport.cov,physicalCov] at h
  change Tendsto _ _ (𝓝 (r b * r t * (1 * 1 * _))) at h
  simp only [one_mul] at h
  exact h

/-- Both conventions use the actual clock at a deterministic time.
The second time can be the cap, and it need not follow the level. -/
theorem hitTime_logClock_covariance (hb : b ∈ Ico 0 H) (ht : t ∈ Icc 0 H) (h : CutoffKind) :
    Tendsto (fun n => population n * covariance (S.hitTime H b n)
      (fun ω => -Real.log (S.cutoffAt h n ω t)) (runLaw M.toSamplerData n)) atTop
      (𝓝 (-oracleXiCov M c C κ b (cutTest M (r b) (fun _ => 1))
        t (cutTest M (r t) (fun _ => 1)))) := by
  have h' := S.report_covariance κ hc hcC hS (unitReport d hb 0) (.physical ⟨t,ht⟩ (.logClock h))
  simp only [AdaptiveReport.cov,physicalCov] at h'
  change Tendsto _ _ (𝓝 ((-1 : ℝ) * 1 * (1 * 1 * _))) at h'
  simp only [mul_one,one_mul,neg_one_mul] at h'
  exact h'

theorem hitTime_variance (hb : b ∈ Ico 0 H) :
    Tendsto (fun n => population n * variance (S.hitTime H b n) (runLaw M.toSamplerData n))
      atTop (𝓝 (scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b)) := by
  rw [← oracleXiCov_strict_unit M c C κ hb.1]
  apply (S.hitTime_covariance κ hc hcC hS hb hb).congr
  intro n
  have hm : Measurable (S.hitTime H b n) :=
    ((measurable_of_countable (fun j : ℕ => (j:ℝ))).comp (S.measurable_hit H b n)).div_const _
  rw [covariance_self hm.aemeasurable]

theorem survival_relative_variance (hb : b ∈ Ico 0 H) :
    Tendsto (fun n => population n * variance (S.survival H b n) (runLaw M.toSamplerData n) / (r b)^2)
      atTop (𝓝 (scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b)) := by
  have hv := (S.survival_covariance κ hc hcC hS hb hb).div_const ((r b)^2)
  rw [← sq,mul_div_cancel_left₀ _ (pow_ne_zero 2 (show r b ≠ 0 from (Real.exp_pos _).ne')),
    oracleXiCov_strict_unit M c C κ hb.1] at hv
  apply hv.congr
  intro n
  have hm : Measurable (S.survival H b n) :=
    (measurable_of_countable (fun j : ℕ => (1 - 1 / population n) ^ j)).comp (S.measurable_hit H b n)
  rw [covariance_self hm.aemeasurable]

end ParticleReview.AdaptiveRule
