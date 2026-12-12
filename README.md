# A joint central limit theorem for nested sampling

Nested sampling estimates the evidence $Z = \int L(x)p(x)\,dx$ by repeatedly removing the lowest-likelihood live particle and replacing it with a new one. This repository proves in Lean 4 how the errors in the evidence estimate, averages over the live population and the prior mass at the cutoff fluctuate **together** when replacements use a fixed number of Metropolis attempts. The main theorem is `NestedSampling.generalJointCLT`. [Read the theorem and its proof](Solution.lean#L17)

## The sampler and the theorem

Start with $N$ independent particles from the prior. At each deletion, break ties by a fresh random ordering, choose a surviving particle uniformly, and make exactly $T \ge 1$ Gaussian random-walk Metropolis attempts under the likelihood constraint. A rejected proposal consumes an attempt and retains the current position. The proof uses the law of this finite sampler, including the dependence introduced by starting each replacement from a survivor. [Sampler definitions](model/Challenge.lean#L163) · [Conditional replacement law](MetropolisBirth.lean)

The theorem applies in dimension $d \ge 2$ to a positive, normalized $C^2$ prior density with finite second moment. The likelihood has the form $L(x)=\exp(-(V(x)/2)^b)$, where $b>0$ and $V$ is $C^3$, attains minimum zero and has a uniformly positive Hessian lower bound. The proposal covariance is positive definite. Observations use a fixed finite family of bounded continuous test functions containing both the constant one and the likelihood. Historical records also allow finite linear combinations of tests obtained by applying the model’s cut and replacement operators to that family. [Model](model/Challenge.lean#L62) · [Admissible tests](model/Challenge.lean#L403)

- **Joint path limit.** Fix a horizon $H \ge 0$ and measure time in units of $N$ deletions. Center the observations at their deterministic limits and multiply by $\sqrt{N}$. As $N$ grows, the raw vector converges in distribution in the Skorokhod $J_1$ topology. Its polygonal interpolation converges in distribution in the uniform topology. A single continuous, centered Gaussian law describes the historical records, moving cuts, live averages, current and revealed cutoff masses, their logarithmic clocks, and completed evidence. The function `limitCov` gives the covariance between any two coordinates at any two times. [Path theorem](FullObservationPathLimit.lean) · [Gaussian law](FullObservationGaussian.lean)
- **Moments and bias.** Both path versions satisfy convergence of supremum moments and mixed moments at finitely many observation times. On the original observation scale, the bias is $o(N^{-1/2})$ uniformly in time, and $N$ times the covariance converges to `limitCov` uniformly over pairs of times. The proof also bounds the errors in the live, mass and clock approximations on the sampler’s own probability space. [Path moments](FullObservationMoments.lean) · [Observation moments](model/Challenge.lean#L734) · [Companion estimates](model/Challenge.lean#L774)
- **Evidence at the stopping time.** The total estimate is the weighted sum of discarded likelihoods plus the remaining weight times the post-replacement live likelihood mean. The theorem gives the joint fluctuations of both components and their total. For a tolerance $\delta>0$, the sampler stops at the first event where the live remainder is strictly less than $\delta$ times the discarded sum. If $H$ exceeds the deterministic crossing time $t_\delta$, the stopping index divided by $N$ converges in probability to $t_\delta$, and the reported total, centered at $Z$ and scaled by $\sqrt{N}$, has the Gaussian limit of the evidence coordinate at that time. [Estimator and stopping rule](model/Challenge.lean#L217) · [Joint evidence limit](ExtendedEvidencePathLimit.lean) · [Stopping theorem](StoppingPath.lean#L206)

## How the proof fits together

The proof first constructs a joint limit for records of the initial particles and subsequent births, their moving cuts, and averages over the live particles. It includes the likelihood itself among the recorded functions. This lets it express completed evidence in terms of the historical and live likelihood paths. The difference between this expression and the sampler’s scaled evidence fluctuation vanishes in mean square, uniformly over the observation horizon. Applying the same projection to the joint limit gives the evidence variance and its covariance with every other observation. [Joint source law](FullSourceApproximation.lean#L61) · [Approximation on the sampler](FullObservationApproximation.lean#L110) · [Evidence covariances](GaussianEvidenceCovariance.lean)

## Build and inspect the proof

With the Lean toolchain manager `elan` installed, run these commands from the repository root. The project pins Lean and Mathlib to version 4.35.0.

```sh
lake build Solution
lake env lean --stdin <<'LEAN'
import Solution
#check NestedSampling.generalJointCLT
#print axioms NestedSampling.generalJointCLT
LEAN
```

The axiom check reports `propext`, `Classical.choice` and `Quot.sound`. The root `Challenge.lean` preserves the original benchmark statement with its `sorry` placeholder. Lake builds the model from `model/Challenge.lean`, and `import Solution` loads the proved theorem. Lean’s comparator matched the exported solution against the original benchmark, and the default Lean kernel accepted the proof. [Benchmark](Challenge.lean#L837) · [Build configuration](lakefile.toml) · [Solution](Solution.lean)
