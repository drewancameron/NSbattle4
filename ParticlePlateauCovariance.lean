module

public import ParticlePlateauEvidence
public import ParticlePlateauPayoffReport

/-! # The two covariance slots for signed state marks

The target formula only uses the target prior, comparison and attempted
kernels. A separate linearity argument uses the exact mixed second moments
of reports on the same physical row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Plateau.Weights
variable {m d a : ℕ} {M : Model d} {S S' : RefreshSchedule M}
  (w : Weights m) (P : RankPresentation S (Fin m × U))
  (P' : RankPresentation S' (Fin m × U)) (T : Fin M.T → w.Transition) {H : ℝ}

/-- The covariance expression is unchanged by the choice of realization.
See `targetSequence_law_of_realizes` for equality of trajectory laws. -/
theorem evidenceCov_eq (hp : P.prior = P'.prior) (hL : P.likelihood = P'.likelihood)
    (hH : 0 ≤ H) (g : Fin a → Fin m → ℝ) :
    w.evidenceCov P T hH g = w.evidenceCov P' T hH g := by
  ext i j
  simp only [evidenceCov, targetReportCov, targetDrivingCov, TargetReport.nativeCurve,
    payoffReport]
  delta targetTotalCurve targetEvolution targetSupportedWord targetSupportedStep
    targetForcing targetProduct targetStep targetFluidMean
  simp only [RankPresentation.mass, hp, hL]
  rfl

theorem reportEntry_sum (S : RefreshSchedule M) (hrev : S.Reversible)
    (q z : Report d H) (Q : Fin m → Report d H) (c : Fin m → ℝ)
    (he : ∀ n ω, reportValue S q n ω = ∑ i, c i * reportValue S (Q i) n ω) :
    reportEntry S q z = ∑ i, c i * reportEntry S (Q i) z := by
  apply tendsto_nhds_unique (reportValue_second_moment S hrev q z)
  apply (tendsto_finsetSum Finset.univ fun i _ =>
    (reportValue_second_moment S hrev (Q i) z).const_mul (c i)).congr
  intro n
  have hi (i) : Integrable (fun ω => c i * (reportValue S (Q i) n ω * reportValue S z n ω))
      (runLaw M.toSamplerData n) :=
    ((reportValue_memLp_two S hrev (Q i) n).integrable_mul
      (reportValue_memLp_two S hrev z n)).const_mul _
  simp only [he, Finset.sum_mul, mul_assoc]
  rw [integral_finsetSum _ (fun i _ => hi i)]
  simp only [integral_const_mul]

end ParticleReview.Plateau.Weights
