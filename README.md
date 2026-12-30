# A joint central limit theorem for nested sampling

Nested sampling estimates the evidence $Z = \int L(x)p(x)\,dx$ by repeatedly removing the lowest-likelihood live particle and replacing it with a new one. This repository proves in Lean 4 how the errors in the evidence estimate, averages over the live population and the prior mass at the cutoff fluctuate **together** when replacements use a fixed number of Metropolis attempts. The main theorem is `NestedSampling.generalJointCLT`. [Read the theorem and its proof](Solution.lean#L17)

**Adaptive proposals.** [`ParticleReview.adaptiveGeneralJointCLT`](ParticleAdaptiveJoint.lean#L68) proves that estimating the proposal covariance from the surviving particles preserves the joint Gaussian limit of the deterministic oracle. [Theorem and examples](#adaptive-proposal-covariance)

**[Genuinely unbounded weighted marks](research/particle-landscape/weighted-laws.md).** On the increasing-score Lomax product, Lean proves marginal Gaussian limits for the original completed numerator and posterior of $x^\gamma g(y)$ when $0<\gamma<1/2$ and $|g|\le1$. One truncation level controls every population size and every completed event on a fixed horizon. The fitted and reference rules share the limiting variances at both strict searches. A [signed cylinder](research/particle-landscape/CheckExtensions.lean#L5252) gives two unbounded tails and exact zero centres.

**[Unbounded posterior averages on a singular prior](research/particle-landscape/intrinsic-laws.md).** The decreasing score $1/(1+x)$ gives a Lomax position posterior with mean one and infinite second moment. Lean proves a Gaussian limit, vanishing scaled bias and convergence of the actual scaled variance for the original estimate at the first strict hit. The proof covers every measurable mark of at most linear growth and both the fitted and reference rules. Under the opposite score a missing ray can return at every birth, with arbitrarily small return probability on positive-probability initial clouds. [Public examples](research/particle-landscape/CheckExtensions.lean#L5107) · [Contracts](research/particle-landscape/IntrinsicTargets.lean)

**[Mixed moments for shared sections](research/particle-landscape/section-gaussian.md#higher-moments-on-the-labelled-rows).** For bounded marks, Lean proves convergence of every fixed mixed moment of the exact sampler’s centred, scaled totals and posterior averages. This holds at the first strict stop and for deadlines eventually past the crossing by a fixed positive margin. The limit uses the joint Gaussian covariance, including the response of the live cloud. For a growing pool, an event error of $o(N^{-d})$ suffices through degree $2d$. [Lean guide](research/particle-landscape/section-gaussian-lean.md#higher-mixed-moments) · [Contracts](research/particle-landscape/SectionHigherTargets.lean) · [Examples](research/particle-landscape/CheckExtensions.lean#L5026)

**[Exact shared sections](research/particle-landscape/section-laws.md).** Even when a conditional section can be arbitrarily small, Lean now controls the cut chosen by the live cloud, including tied survivors. For atomless conditional ranks, [the stopped result](ParticleSectionEndpoint.lean) gives consistency of bounded totals and posterior averages. On the [folded square](ParticleSectionSquare.lean), tolerance one gives a crossing at $\log 4$. [Public examples](research/particle-landscape/CheckExtensions.lean#L4670)

**[Growing conditional pools](research/particle-landscape/growing-laws.md).** With $m_N$ fresh candidates from the full prior, $m_N/N\to\infty$ suffices for the stopped Gaussian limits of exact conditional redraws, and $m_N/N^2\to\infty$ for the scaled bias and variance. [The shared-auxiliary comparison](ParticleSharedSubpower.lean) also allows arbitrarily small conditional sections. [Public examples](research/particle-landscape/CheckExtensions.lean#L4561)

The literature review compares the sampler with last-particle splitting, Fleming–Viot systems and branching systems with extreme selection. It also derives a fixed-level survival estimate and the leading covariance between two live labels. [Particle systems with killing and selection](PARTICLE_SYSTEMS_LITERATURE_REVIEW.md)

An analytical consequence of the joint CLT is that finite Gaussian Metropolis replacement strictly increases clock variance above the ideal Poisson benchmark. The excess equals twice the integrated parent–child covariance of the clock response. [Proof and Gaussian check](CLOCK_VARIANCE_EXCESS.md)

## The sampler and the theorem

Start with $N$ independent particles from the prior. At each deletion, break ties by a fresh random ordering, choose a surviving particle uniformly, and make exactly $T \ge 1$ Gaussian random-walk Metropolis attempts under the likelihood constraint. A rejected proposal consumes an attempt and retains the current position. The proof uses the law of this finite sampler, including the dependence introduced by starting each replacement from a survivor. [Sampler definitions](model/Challenge.lean#L163) · [Conditional replacement law](MetropolisBirth.lean)

The theorem applies in dimension $d \ge 2$ to a positive, normalized $C^2$ prior density with finite second moment. The likelihood has the form $L(x)=\exp(-(V(x)/2)^b)$, where $b>0$ and $V$ is $C^3$, attains minimum zero and has a uniformly positive Hessian lower bound. The proposal covariance is positive definite. Observations use a fixed finite family of bounded continuous test functions containing both the constant one and the likelihood. Historical records also allow finite linear combinations of tests obtained by applying the model’s cut and replacement operators to that family. [Model](model/Challenge.lean#L62) · [Admissible tests](model/Challenge.lean#L403)

- **Joint path limit.** Fix a horizon $H \ge 0$ and measure time in units of $N$ deletions. Center the observations at their deterministic limits and multiply by $\sqrt{N}$. As $N$ grows, the raw vector converges in distribution in the Skorokhod $J_1$ topology. Its polygonal interpolation converges in distribution in the uniform topology. A single continuous, centered Gaussian law describes the historical records, moving cuts, live averages, current and revealed cutoff masses, their logarithmic clocks, and completed evidence. The function `limitCov` gives the covariance between any two coordinates at any two times. [Path theorem](FullObservationPathLimit.lean) · [Gaussian law](FullObservationGaussian.lean)
- **Moments and bias.** Both path versions satisfy convergence of supremum moments and mixed moments at finitely many observation times. On the original observation scale, the bias is $o(N^{-1/2})$ uniformly in time, and $N$ times the covariance converges to `limitCov` uniformly over pairs of times. The proof also bounds the errors in the live, mass and clock approximations on the sampler’s own probability space. [Path moments](FullObservationMoments.lean) · [Observation moments](model/Challenge.lean#L734) · [Companion estimates](model/Challenge.lean#L774)
- **Evidence at the stopping time.** The total estimate is the weighted sum of discarded likelihoods plus the remaining weight times the post-replacement live likelihood mean. The theorem gives the joint fluctuations of both components and their total. For a tolerance $\delta>0$, the sampler stops at the first event where the live remainder is strictly less than $\delta$ times the discarded sum. If $H$ exceeds the deterministic crossing time $t_\delta$, the stopping index divided by $N$ converges in probability to $t_\delta$, and the reported total, centered at $Z$ and scaled by $\sqrt{N}$, has the Gaussian limit of the evidence coordinate at that time. [Estimator and stopping rule](model/Challenge.lean#L217) · [Joint evidence limit](ExtendedEvidencePathLimit.lean) · [Stopping theorem](StoppingPath.lean#L206)

## Adaptive proposal covariance

At each event the sampler fits $\kappa>0$ times the empirical covariance of all $N-1$ survivors, including tied copies and the future seed. A singular fit gives the identity. The oracle uses the covariance of the constrained prior at the corresponding deterministic time, with the same multiplier. Both algorithms use the same number of Metropolis attempts. [Fitted rule](ParticleAdaptiveRawRule.lean) · [Oracle](ParticleAdaptiveRawRows.lean)

For every original model, test family and finite $H\ge0$, **one continuous Gaussian law** describes both algorithms. It covers the full vector of records, moving cuts, live means, masses, clocks and evidence, with both path limits, all moment conclusions, and uniform limits for the scaled bias and actual covariance. The [covariance formula](ParticleRawJointDefs.lean#L22) uses the time-dependent oracle kernel in both arguments.

For fixed $\delta>0$, the first strict evidence stop exists on every stream. When $t_\delta<H$, the stopping index divided by $N$ converges in probability to $t_\delta$ and the reported evidence has the Gaussian limit at that crossing. The estimator uses exact deletion weights and the live mean after replacement.

Import `ParticleExtensions` and open `NestedSampling ParticleReview`. The call `adaptiveGeneralJointCLT M κ F H hκ hH` supplies the common law and both sets of conclusions. [Proof guide](research/particle-landscape/adaptive-joint.md) · [Exact target check](research/particle-landscape/AdaptiveJointTargets.lean#L257) · [Ten examples](research/particle-landscape/CheckExtensions.lean#L3624) · [Other particle results](research/particle-landscape/README.md)

## Broader kernels, priors and likelihoods

Import `ParticleExtensions` for the **joint finite-dimensional limit of strict threshold reports, marked totals and records** on the smooth model. A fixed ordered list of prior-reversible proposals and bounded Borel marks suffice. At each level $0\le b<H$ the four reports are the capped clearance time, product survival estimate, conditional mean and unnormalised marked mass. Completed totals use exact deletion weights and may include time $H$. One Gaussian law gives all cross-covariances and all mixed moments of the scaled errors. [Joint theorem](ParticleJointLaw.lean) · [Public example](research/particle-landscape/CheckExtensions.lean) · [Variance and genealogy](research/particle-landscape/next-session.md)

**A single run with logged seed labels gives covariance estimates for the four threshold reports.** Each child inherits its seed’s initial family even when it moves. [The two-time theorem](ParticleGenealogy.lean) controls the raw and fitted family products uniformly for finite lists of bounded Borel marks. [The threshold theorem](ParticleGenealogicalInference.lean) gives consistency for the limiting and actual scaled covariance matrices and a standard-normal pivot for every contrast with positive limiting variance. [The readout](ParticleThresholdLog.lean) uses event indices, observed live means, family counts and marked family sums.

**A positive semidefinite fit includes completed marked totals.** [`jointGenealogicalCovariance`](ParticleG3Covariance.lean) gives uniform row $L^2$ consistency on the full time square for moving cuts and completed totals. [`jointGenealogicalInference`](ParticleG3Inference.lean) covers mixed lists of capped strict reports and signed totals, with a [logged-array formula](ParticleG3Log.lean). For the Gaussian walk the same seed history gives [evidence](ParticleG3Evidence.lean) and [posterior](ParticleG3Posterior.lean) standard errors at fixed horizons and the first uncapped strict stop. [Estimator and proof](research/particle-landscape/inference.md)

Import `KernelExtension` for two extensions. On the original smooth model, the joint path CLT for **records and moving cuts** permits any fixed ordered list of prior-reversible Markov proposals. Every attempt uses the strict cut and a rejection consumes the attempt. One Gaussian law gives both path limits and the moment conclusions. The factors need not commute. [Path theorem](RefreshRecordCutMoments.lean) · [Fixed bounded Borel records](RefreshRecordPathCLT.lean)

For **records of bounded measurable tests**, the target prior can be the image of the smooth prior under a measurable map that preserves likelihood ranks and has a measurable right inverse. On standard Borel targets the moves may be any fixed list reversible for the target prior. Examples include a half-line prior with infinite second moment and, with independent prior redraws, a singular planar prior with a jump in the likelihood. The record theorem uses an auxiliary smooth model and excludes likelihood levels of positive prior probability. The full joint result for live coordinates, clocks, evidence and stopping under these extensions remains open. [Target theorem](RankKernels.lean) · [Heavy tail](RankHeavyTail.lean) · [Singular example](RankRedraw.lean) · [Scope and proof](KernelExtension.lean)

## How the proof fits together

The proof first constructs a joint limit for records of the initial particles and subsequent births, their moving cuts, and averages over the live particles. It includes the likelihood itself among the recorded functions. This lets it express completed evidence in terms of the historical and live likelihood paths. The difference between this expression and the sampler’s scaled evidence fluctuation vanishes in mean square, uniformly over the observation horizon. Applying the same projection to the joint limit gives the evidence variance and its covariance with every other observation. [Joint source law](FullSourceApproximation.lean#L61) · [Approximation on the sampler](FullObservationApproximation.lean#L110) · [Evidence covariances](GaussianEvidenceCovariance.lean)

## Evidence variance

Lean proves consistency of a **fully within-single-run plug-in variance estimator** for completed evidence at every deterministic horizon $H\ge0$ and at the first strict stop for every $\delta>0$. The original particles fit the likelihood cuts and approximate each of the $T$ Metropolis attempts. A backward recursion gives a response on the observed particle positions. The estimator combines its initial-cloud variance with $1/N$ times the sum of its live-cloud variances over completed event cells. The required inputs are the recorded positions and deterministic evaluations of the potential, the likelihood, the normalized prior density and the Gaussian proposal density. At $H=0$ the formula gives the initial likelihood variance with divisor $N$. [Estimator](EvidenceWithinRunEstimator.lean) · [Finite-sum formula](EvidencePrefixGridVariance.lean) · [Consistency proof](EvidenceWithinRunConsistency.lean)

At the first event with $R_k<\delta S_k$, let $\widehat Z=S_k+R_k$ use the exact deletion weights and the post-replacement live remainder. If $\widehat V$ is the within-run estimate of the root-$N$ variance, the evidence standard error is $\sqrt{\widehat V/N}$ and the log-evidence standard error is $\sqrt{\widehat V/N}/\widehat Z$. Lean proves that both centered, studentized statistics converge to a standard normal on the original run law. The same statements hold at a fixed horizon. Import `EvidenceInference` for the scalar theorems `reportedEvidence_standardNormal` and `reportedLogEvidence_standardNormal`. [Scalar exports](EvidenceInference.lean) · [Strict-stop pivot](EvidenceWithinRunConsistency.lean) · [Fixed-horizon and log-evidence pivots](EvidenceWithinRunPivots.lean)

As a fixed-horizon benchmark, Lean proves consistency and standard-normal evidence and log-evidence pivots for the scalar C1 estimator. C1 uses the original initial cloud **and independent auxiliary draws** for prior calibration, rejection sampling and simulated responses. `evidenceStandardError` scales its estimated asymptotic standard deviation by $1/\sqrt{N}$. The log-evidence standard error divides that result by the completed evidence. [C1 estimator and pivots](EvidenceVarianceEstimator.lean) · [Simulation law](EvidenceInnerSimulation.lean)

The uncapped reported total also satisfies $\sqrt{N}(\mathbb E\widehat Z-Z)\to0$ and $N\operatorname{Var}(\widehat Z)\to V(t_\delta)$. Consequently the single-run estimate $\widehat V/N$ divided by the actual row variance converges in probability to one. Import `EvidenceInference` for `reportedEvidence_bias_variance_tendsto` and `reportedEvidenceVariance_ratio_consistent`. [Stopped moments](EvidenceReportedMoments.lean) · [Scalar exports](EvidenceInference.lean)

## Run the Gaussian estimator

The Python reference implementation records the initial particles, deleted labels and birth positions. A saved record includes the Gaussian model, proposal covariance, attempt count and first strict hit. With Python and NumPy installed, the following example simulates one displaced Gaussian run and prints the estimate at its first strict hit.

```sh
python3 - <<'PYTHON'
import numpy as np
from numerical.evidence import fixture, simulate

model = fixture("G5")
run = simulate(model, 64, 4, np.random.default_rng(314159), delta=0.05)
run.save("gaussian-run.npz")
PYTHON
python3 numerical/evidence.py gaussian-run.npz
```

The output includes the exact-weight dead sum, post-replacement live remainder, fitted root-$N$ variance, and standard errors for evidence and log evidence. Use `--event K` to replay any completed prefix of the saved run. The matched coverage study uses 24,000 independent trajectories across two Gaussian models, two deterministic crossings and three population sizes. Its report includes pointwise Monte Carlo intervals, the fitted-to-empirical variance ratio and the number of initial particles available at the deepest fitted cut. Reproducing the study and its figure also requires SciPy and Matplotlib. [Reference implementation](numerical/evidence.py) · [Coverage results and reproduction commands](numerical/RESULTS.md)

### Fit the variance from a subset of the initial particles

Use `--anchors auto` to fit on the first $m=\min(N,\lceil4\sqrt N\rceil)$ initial particles. An integer argument selects a specific budget. At physical event $k$, the fit uses $\lfloor mk/N\rfloor$ cells and the same $T$ Metropolis attempts in its transition calculation. Each cell estimates its response variance from the anchors admitted at that cell. The physical run supplies the completed total and its first strict hit. If those are already available, `anchor_variance` needs only the selected initial positions, model, attempt count and cell count. [Python implementation](numerical/evidence.py)

```sh
python3 numerical/evidence.py gaussian-run.npz --anchors auto
```

Import `EvidenceAnchorInference` for the fixed-horizon and strict-stop evidence and log-evidence pivots. For any deterministic $2\le m(N)\le N$ with $m(N)\to\infty$, `subsampledReportedEvidenceVariance_ratio_consistent` proves that $\widehat V/N$ estimates the actual variance of the reported total in relative error. At bounded horizons and fixed dimension, fitting takes $O(Tm^3)$ work and $O(m^2)$ memory. The automatic budget therefore gives $O(TN^{3/2})$ work and $O(N)$ memory. [Inference theorems](EvidenceAnchorInference.lean) · [Budget and event index](EvidenceAnchorTransfer.lean)

In the Gaussian study, strict-stop 95% evidence coverage with 91 anchors at $N=512$ ranged from 94.4% to 95.8% across four settings. At the deeper crossing, every one of the 2,000 reported fits had a cell with a single eligible anchor. Such a cell contributes zero empirical variance. The output field `min_anchors` gives the smallest admitted count across fitted cells. Doubling the budget reduced discrepancies with dense replay. The study reports paired comparisons, uncertainty and machine-specific timings. [Coverage and cost](numerical/ANCHOR_RESULTS.md)

## Joint stopping time and weighted posterior inference

Import `PosteriorInference` for the joint law of the first strict hit and its exact evidence report, and for posterior inference on a prescribed finite family of bounded continuous observables. `jointStoppedEvidence_clt` gives the bivariate Gaussian with its full covariance. `completedPosterior_clt` and `reportedPosterior_clt` give the joint evidence and posterior ratio laws. The reported vector also includes the stopping-time fluctuation. [Stopping theorem](JointStoppedEvidence.lean) · [Posterior CLTs](PosteriorCLT.lean) · [Public inference import](PosteriorInference.lean)

The covariance fit uses shared initial anchors for the likelihood and every marked likelihood. It allows any deterministic growing anchor budget up to the physical population. `posteriorStandardError` gives the standard error of a specified posterior contrast from one run. A contrast has positive limiting variance exactly when it is nonconstant under the prior. The fixed and reported studentized contrasts then converge to a standard normal. [Fitted covariance and standard errors](PosteriorAnchorInference.lean) · [Nondegeneracy](PosteriorNondegeneracy.lean)

For a saved Gaussian run, the callback supplies one column per observable. The covariance returned by Python includes the physical population divisor.

```python
import numpy as np
from numerical.evidence import Run
from numerical.posterior import evaluate_posterior

run = Run.load("gaussian-run.npz")
def observables(x):
    phase = x[:, 0] + 0.3 * x[:, 1]
    return np.column_stack((np.sin(phase), np.cos(phase)))

fit = evaluate_posterior(run, run.stop_index, observables)
print(fit.means, np.sqrt(np.diag(fit.covariance)))
```

The Gaussian replay compares observed and predicted stopping fluctuations and measures posterior coverage at both endpoints on the same trajectories. [Calibration results and reproduction](numerical/POSTERIOR_RESULTS.md) · [Proof and verification record](STOPPING_AND_POSTERIOR_PLAN.md#verified-extension)

## Build and inspect the proof

With the Lean toolchain manager `elan` installed, run these commands from the repository root. The project pins Lean and Mathlib to version 4.35.0.

```sh
lake build Solution PosteriorInference ParticleExtensions
lake env lean research/particle-landscape/AdaptiveJointTargets.lean
lake env lean --stdin <<'LEAN'
import Solution
import PosteriorInference
import ParticleExtensions
#check NestedSampling.generalJointCLT
#check ParticleReview.adaptiveGeneralJointCLT
#check NestedSampling.exists_jointStoppedEvidence_clt
#check NestedSampling.reportedPosterior_nonconstant_standardNormal
#check ParticleReview.jointGenealogicalCovariance
#check ParticleReview.jointGenealogicalInference
#print axioms NestedSampling.generalJointCLT
#print axioms ParticleReview.adaptiveGeneralJointCLT
#print axioms ParticleReview.jointGenealogicalInference
LEAN
```

The axiom check reports `propext`, `Classical.choice` and `Quot.sound`. The root `Challenge.lean` preserves the original benchmark statement with its `sorry` placeholder. Lake builds the model from `model/Challenge.lean`, and `import Solution` loads the proved theorem. Lean’s comparator matched the exported solution against the original benchmark, and the default Lean kernel accepted the proof. [Benchmark](Challenge.lean#L837) · [Build configuration](lakefile.toml) · [Solution](Solution.lean)
