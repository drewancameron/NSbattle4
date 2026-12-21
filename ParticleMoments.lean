module

public import ParticleJoint
public import ParticleHitComparison
public import ParticleTotal
public import ParticleDrivingMoments
public import ParticleMomentTransfer

/-! # Joint Gaussian law and limiting second moments for physical reports -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview
variable {d p : ℕ} {M : Model d} (S : RefreshSchedule M) {H : ℝ}

theorem report_approximation (hrev : S.Reversible) (q : Report d H) :
    RegularCurve H (reportCurve S q) ∧
    RowL2 M (fun n ω => reportValue S q n ω -
      S.generalDrivingNoise q.time (reportCurve S q 0) (reportCurve S q) n ω) :=
  report_comparison S hrev (hitComparison S) (totalComparison S) q

theorem reportValue_memLp_two (hrev : S.Reversible) (q : Report d H) (n : ℕ) :
    MemLp (reportValue S q n) 2 (runLaw M.toSamplerData n) := by
  obtain ⟨hr,hc⟩ := report_approximation S hrev q
  simpa only [Pi.add_def,sub_add_cancel] using
    (hc.1 n).add (driving_memLp S q.time.2 hr n)

theorem reportValue_mean (hrev : S.Reversible) (q : Report d H) :
    Tendsto (fun n => ∫ ω, reportValue S q n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 0) := by
  obtain ⟨hr,hc⟩ := report_approximation S hrev q
  exact hc.mean (driving_memLp S q.time.2 hr) (driving_mean S q.time.2 hr)

theorem reportValue_second_moment (hrev : S.Reversible) (q q' : Report d H) :
    Tendsto (fun n => ∫ ω, reportValue S q n ω * reportValue S q' n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 (generalDrivingCov M q.time (reportCurve S q 0) (reportCurve S q)
        q'.time (reportCurve S q' 0) (reportCurve S q'))) := by
  obtain ⟨hr,hc⟩ := report_approximation S hrev q
  obtain ⟨hr',hc'⟩ := report_approximation S hrev q'
  exact hc.mixed hc' (driving_memLp S q.time.2 hr) (driving_memLp S q'.time.2 hr')
    (driving_lpNorm_tendsto S hrev q.time hr) (driving_lpNorm_tendsto S hrev q'.time hr')
    (driving_second_moment S hrev q.time q'.time hr hr')

/-- One finite-dimensional CLT, with deterministic levels and times chosen
before sampling. The covariance includes all mixed blocks on the original law. -/
theorem report_joint_clt (hrev : S.Reversible) (hH : 0 ≤ H) (Q : Fin p → Report d H) :
    (reportCov S Q).PosSemidef ∧
    TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun i => reportValue S (Q i) n ω))
      atTop id (runLaw M.toSamplerData) (multivariateGaussian 0 (reportCov S Q)) ∧
    (∀ i n, MemLp (reportValue S (Q i) n) 2 (runLaw M.toSamplerData n)) ∧
    (∀ i, Tendsto (fun n => ∫ ω, reportValue S (Q i) n ω ∂runLaw M.toSamplerData n)
      atTop (𝓝 0)) ∧
    (∀ i j, Tendsto (fun n => ∫ ω, reportValue S (Q i) n ω * reportValue S (Q j) n ω
      ∂runLaw M.toSamplerData n) atTop (𝓝 (reportCov S Q i j))) := by
  obtain ⟨hs,hc⟩ := joint_of_comparisons S hrev hH Q (fun i => report_approximation S hrev (Q i))
  exact ⟨hs,hc,fun i => reportValue_memLp_two S hrev (Q i),
    fun i => reportValue_mean S hrev (Q i),
    fun i j => reportValue_second_moment S hrev (Q i) (Q j)⟩

end ParticleReview
