module

public import ParticleLateVarianceLimit
public import ParticleLateScoreFit
public import ParticleHorizonPivot
import ParticleG3Gaussian

/-! # The limiting variance and the G3 fit at late indices

The index may depend on the original row. It need only eventually
exceed each fixed integer horizon on every stream. The deterministic
reference time in the moving variance comparison can diverge at any rate.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {k : EventRule M}

theorem scheduledTotalVariance_likelihood {t : ℝ} (ht : 0 ≤ t) :
    scheduledTotalVariance (.gaussian M) t M.likelihood = evidenceAsymptoticVariance M t := by
  rw [scheduledTotalVariance,g3Gaussian_target M ht ht (EvidenceBounds.likelihood M)
    (EvidenceBounds.likelihood M),markedLimitCov_likelihood M (scalarEvidenceTests M),
    limitCov_evidence_diagonal M _ ht]

theorem scheduledTotalVariance_tendsto :
    Tendsto (fun l : ℕ => scheduledTotalVariance (.gaussian M) l M.likelihood)
      atTop (𝓝 (lateVariance M)) :=
  ((evidenceAsymptoticVariance_tendsto M).comp tendsto_natCast_atTop_atTop).congr
    (fun l => (scheduledTotalVariance_likelihood M (Nat.cast_nonneg l)).symm)

/-- The G3 likelihood fit is consistent for the limiting variance even
when the event number is selected on the observed row. -/
theorem g3EvidenceVariance_late
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |g3EvidenceVariance M n (k n ω) ω - lateVariance M|}) atTop (𝓝 0) :=
  lateCov_moving (.gaussian M) (RefreshSchedule.gaussian_reversible M)
    (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
    (scheduledTotalVariance_tendsto M) hl ε hε

/-- The Gaussian limit, actual scaled moments and observed fit share
a single variance parameter for a rule satisfying these limits. -/
structure LateEvidenceLimits (k : EventRule M) : Prop where
  clt : TendstoInDistribution (evidenceError M k) atTop id (runLaw M.toSamplerData)
    (gaussianReal 0 (lateVariance M).toNNReal)
  bias : Tendsto (fun n => ∫ ω, evidenceError M k n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0)
  variance : Tendsto (fun n => population n * ProbabilityTheory.variance (evidenceAt M k n)
    (runLaw M.toSamplerData n)) atTop (𝓝 (lateVariance M))
  fit : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |g3EvidenceVariance M n (k n ω) ω - lateVariance M|}) atTop (𝓝 0)

variable {M} {u : ℕ → ℝ}

theorem LateEvidenceLimits.standardNormal (h : LateEvidenceLimits M k) :
    TendstoInDistribution (fun n ω => evidenceError M k n ω / Real.sqrt (lateVariance M))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  refine studentized_gaussian_rows (lateVariance_pos M) h.clt (fun _ => measurable_const) ?_
  intro ε hε
  simp [hε.not_ge]

/-- Studentization at the observed index, with a moving deterministic
variance comparison and relative consistency for the actual variance. -/
theorem LateEvidenceLimits.inference (h : LateEvidenceLimits M k)
    (hm : ∀ n, Measurable (k n)) (hu : Tendsto u atTop atTop) : EvidenceLimits M k u := by
  have hv := lateVariance_pos M
  have htrend : Tendsto (fun n => evidenceAsymptoticVariance M (u n)) atTop (𝓝 (lateVariance M)) :=
    (evidenceAsymptoticVariance_tendsto M).comp hu
  let V := fun n ω => g3EvidenceVariance M n (k n ω) ω
  refine ⟨h.bias,by simpa only [sub_self] using h.variance.sub htrend,
    by simpa only [div_self hv.ne'] using! h.variance.div htrend hv.ne',?_,?_,?_⟩
  · intro ε hε
    simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      V _ hv h.variance h.fit ε hε
  · refine studentized_gaussian_rows hv h.clt (fun _ => measurable_const) ?_
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp htrend ε hε] with n hn
    rw [Real.dist_eq] at hn
    simp [hn.not_ge]
  · have hf := EvidenceBounds.likelihood M
    have hmV (n) : Measurable (V n) :=
      measurable_g3TotalCov_at_index (.gaussian M) hf.meas hf.meas n (hm n)
    simpa only [g3EvidenceSE,evidenceError,V,div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
      studentized_gaussian_rows hv h.clt hmV h.fit

end ParticleReview.Shrinking
