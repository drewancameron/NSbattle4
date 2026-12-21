module

public import ParticleClearance
public import ParticleSuccess
public import ParticleGramTarget
public import ParticleSeedMoment
public import ParticleClockUniform
public import ParticleStrip
public import ParticleThresholdLog
public import ParticleG3Ordinary
public import ParticleG3Log
public import ParticleG3Evidence
public import ParticleG3Posterior

/-! # Joint limit for strict thresholds, records and completed marked totals

`ParticleReview.jointCLT` gives one finite-dimensional Gaussian law and all
mixed moments for a reversible schedule on the smooth model. The underlying
comparisons are `ParticleReview.hitComparison` and `ParticleReview.totalComparison`.
`ParticleReview.simultaneous_failure_bound` bounds the chance that any level
up to a fixed B below the cap is missed. `ParticleReview.genealogicalCovariance` gives
the raw and fitted two-time covariance limits from one run, uniformly in time
for a fixed finite family of bounded Borel marks. The diagonal count estimate
with the completed-event correction satisfies `ParticleReview.clockFitConsistency`.
For threshold lists, `ParticleReview.genealogicalInference` estimates the
limiting and actual scaled covariance matrices at the observed hits and
studentizes contrasts with strictly positive limiting variance.
`ParticleReview.fittedThresholdCov_fromLog` expresses that fit directly
in terms of the recorded arrays at the supplied likelihood thresholds.
`ParticleReview.jointGenealogicalCovariance` gives one positive semidefinite
Gram matrix for moving cuts and completed totals with a uniform two-time
error bound. `ParticleReview.markedGenealogicalCovariance` identifies the
Gaussian total block with the two-time marked covariance of G5.61.
`ParticleReview.g3Covariance_matrix` compares the fit with the actual
scaled covariance at deterministic times. `ParticleReview.jointGenealogicalInference`
allows any mixture of the four capped threshold reports and completed totals.
`ParticleReview.g3ReportCov_fromLog` computes this fit from the recorded arrays.
For the original Gaussian walk, the evidence and posterior fits also apply
at the uncapped first strict stop for every positive tolerance.
-/
