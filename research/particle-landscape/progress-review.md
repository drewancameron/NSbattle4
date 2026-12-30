# Progress towards the current proof goals

30 December 2026 · [Programme](extension-review.md#3-which-models-are-worth-extending) · [Latest handoff](next-session.md) · [Research map](README.md)

**The next proof should be the actual bias and variance of the increasing-score Lomax reports.** The first three priorities have substantial verified examples, including physical adaptive samplers. The fourth has reached an important boundary. Lean proves Gaussian limits for a genuinely unbounded numerator, but a rare run could still contribute to its scaled variance. The [accompanying analysis](weighted-moment-review.md) gives an argument to check for both the numerator and the posterior. The fifth priority remains largely open for the new geometries.

**One gap in the earlier assessment is already closed.** For the original adaptive Gaussian proposal, bounded posterior observations at the uncapped likelihood stop have actual moment limits. The [new public-import proof](ProgressCheck.lean#L32) composes existing results. A variance estimated from one adaptive run and a joint law with stopping time still need proofs.

I assessed the current working tree against the five priorities and the [two proposed general theorems](extension-review.md#5-two-larger-theorems-to-target). A Gaussian limit here means convergence in distribution of $\sqrt N(Y_N-a)$ to a centred Gaussian of variance $V\ge0$. **Actual moments** mean $\sqrt N(\mathbb E Y_N-a)\to0$ and $N\operatorname{Var}(Y_N)\to V$. A common limit for fitted and reference runs allows each run to stop at its own first strict hit. It implies no pathwise agreement between the runs.

The [completed total](../../ParticleMenuTargetNumbers.lean#L43) $T_j$ uses exact exponential deletion weights and every live copy after replacement. The first strict hit is the first $j\ge1$ at which the live remainder is less than $\delta$ times the dead sum. Equality continues the search. Where both searches are covered, the second has a deterministic deadline eventually beyond the fluid crossing by a fixed positive margin.

| Priority | Verified reach | Open question |
|---|---|---|
| 1. Priors and geometry | Physical one-dimensional and planar fits, both component changes, bounded stopped reports and moments | How far can the physical proposal family vary while retaining the common Gaussian law? |
| 2. Zeros and plateaus | Independent pilot with both variance terms, full-prior asymptotics, fixed-row hits for specified redraws and explicit misses for copying | Which unchanged algorithms actually terminate, and what law results from a restart? |
| 3. Heavy tails and singular support | A bounded rank fit on an infinite-mean prior, two rays and a sequence-valued factor | What happens when the proposal is fitted to the function itself? |
| 4. Unbounded reports | Actual moments for linear growth with bounded $Lu$, marginal Gaussian laws for unbounded $Lu$ | Can the original reports on exceptional paths be controlled in mean square? What if $L$ itself drives an unbounded gap? |
| 5. Shrinking tolerance | Strong fixed-walk, single-peak baseline | How do peak mass, transitions and extinction interact on an increasing horizon? |

## 1. Which sampler is covered?

The [original fixed-walk challenge](../../Solution.lean#L17) is proved. For [fixed reversible factors](../../ParticleRandomRankCLT.lean#L59), a measurable ordering score can even be unbounded on a standard Borel prior. Using that score as a reported payoff or to test the stopping gap is a separate issue.

The [original adaptive theorem](AdaptiveJointTargets.lean#L257) gives a shared Gaussian path law for a survivor fit and its moving oracle, with raw $J_1$ convergence, uniform polygonal convergence and joint path moments. The [fit](../../ParticleAdaptiveRawRule.lean) uses all $N-1$ survivors, including tied labels and the prospective parent, and uses the identity matrix for singular covariance. Its [model](../../model/Challenge.lean#L62) requires $d\ge2$, a positive smooth density, finite second moment and a strongly convex smooth potential. Its [base tests](../../model/Challenge.lean#L409) are bounded continuous, with records in the indicated span.

There are two distinct extensions of scope.

* [Auxiliary encoding](../../ParticleAdaptiveZeroPrior.lean) represents standard Borel targets with a bounded nonnegative score of positive mean, including atoms. It fits on the auxiliary plane. This proves existence of an algorithm on a representation of the prior. Physical distances and covariance need not survive the representation.
* [Physical adaptation](../../ParticleMenuExamples.lean#L36) reads the target survivors themselves. One selector on the interval uses a clipped position variance and chooses steps of length $1/2$ or $1/16$. The [five strict levels](GateTargets.lean#L150) $13/4,7/2,4,5,21/4$ have masses $31/32,15/16,3/4,1/4,3/16$. They include the excluded saddle and loss of the smaller peak. The reference uses the long step at level 4, where it can [bridge the gap in one attempt](../../ParticleMenuBridge.lean), and the short step near level 5. Its switching threshold is existential. The proof neither locates the switch at the saddle nor guarantees mode survival.

The [curved band](MenuTargets.lean#L74) reaches width $1/128$. [Mixtures](mix-laws.md), [tapered gates](gate-laws.md), [hard screens](hard-laws.md) and [direct disc proposals](location-laws.md) go beyond choosing from a fixed finite list. The disc examples include positive-mass measurable restrictions of the square. The whole-plane hard screen uses bounded densities and clipped fitting coordinates while retaining physical displacements. These results establish the requested examples. Applying the raw unregularised Gaussian covariance rule to all these targets would require new estimates.

## 2. What happens on a miss?

For $\alpha=\pi(L>0)$, the [conditional run with an independent pilot](../../ParticleAdaptiveSupportEndpoint.lean#L66) uses $N$ pilot draws and has limiting and actual scaled variance

$$
\alpha^2 V_+ + \alpha(1-\alpha) Z_+^2 .
$$

Here $Z_+$ and $V_+$ belong to the conditional run. The [step-score test](PriorTargets.lean#L110) gives 3 entirely from the pilot because the conditional report is 4 almost surely. A useful further test has both terms strictly positive. The proposed pilot of size asymptotic to $cN$ would divide the second term by $c$.

For the unchanged row, [pure copying](../../ParticleSupportMiss.lean#L313) can miss forever on the all-zero start of probability $(1-\alpha)^N$. A [retained binary flag](../../ParticlePoolPlateau.lean) gives miss probability at least $2^{-N}$ even with a conditional pool. A vanishing miss probability is compatible with both. The [auxiliary deadline](../../ParticleAdaptiveZeroDeadline.lean#L22) returns index zero on a miss, whereas the [native menu deadline](../../ParticleMenuDeadline.lean) reports the final completed event. These conventions matter on a finite row.

[Exact redraws](../../ParticleSliceAlmost.lean) and [independent full pools](../../ParticleSliceFinite.lean) do give almost sure hits under their hypotheses. The quantitative wait bound concerns the first positive deletion. The proof of eventual strict stopping gives no corresponding mean wait bound. A carried tie breaks a plateau one label at a time. A restart or a collective deletion changes the experiment.

## 3. Which tail matters?

On the [product prior](intrinsic-laws.md), $x$ is Lomax with infinite mean and $z=(1+x)^{-1}$ is uniform. Each attempt redraws the radius. The survivor mean rank determines how often to redraw the independent second coordinate. For the increasing score, a missing event $B$ of positive auxiliary mass has [return probability](../../ParticleIntrinsicReentry.lean#L54) $\nu(B)[1-(1-q\bar z)^m]$, with victim rank $q$, survivor mean $\bar z$ and $m$ attempts. It is positive on every cloud but has [no positive essential lower bound](../../ParticleIntrinsicRare.lean) at the first event for each fixed population in the two-ray example. [Sign sequences](../../ParticleIntrinsicSequence.lean) give a function-valued state. The fit still reads a scalar rank.

* With **$L=z$**, $u=x$ has posterior mean one and infinite posterior second moment. Yet $Lu$ is bounded. [Lean](../../ParticleIntrinsicUnbounded.lean) gives actual moments of the original ratio for measurable observables of at most linear growth. The [inverse eighth moment](../../ParticleIntrinsicDenominator.lean) is at most $e^{40}$ at every measurable index for $N\ge16$.
* With **$L=1-z$**, $u=x^\gamma g(y)$ and $|g|\le1$, the [current contract](../../ParticleWeightedReports.lean#L24) gives two marginal Gaussian limits for $0<\gamma<1/2$ at both searches. The [truncation estimate](WeightedTargets.lean) is in probability. One approximating sequence works across selectors. For each selector and error tolerance, the bound eventually covers every population and event on a fixed horizon. Integrating the available inverse-square tail bound cannot prove uniform integrability of squared errors. The preceding inverse moment is for the other score. A radial power alone cannot detect the fitted refresh probability. The [signed bit](CheckExtensions.lean#L5252) can.

**Proposed on paper.** Freeze the energy when the maximum rank first falls below a fixed floor. Use bounded totals to detect exit and small denominators. On the remaining rare rows, bound both errors by the largest radial residual among the inputs before a random cap computed from the initial scores. For the ratio the residual is supported where $L$ is bounded away from zero. The [details and boundary argument](weighted-moment-review.md) give a candidate proof for all the stated powers. For the unsigned mark at $\gamma\ge1/2$, one initial draw already forces an infinite second moment on each row. This last argument concerns moments only.

## 4. What the section results settle

The [exact section sampler](../../ParticleSectionTransfer.lean#L30) provides a template for **joint bounded reports**. Its concrete construction requires a joint disintegration, uniform rank and atomless conditional ranks for every auxiliary value. It needs no uniform lower bound on positive section mass. The [abstract theorem](../../ParticleSectionConcentration.lean#L25) records the birth bound and ordering separately. The kernels defining the disintegration are fixed.

* A [common measurable consistent index](SectionJointTargets.lean) suffices for one multivariate Gaussian law of bounded totals and posterior averages, including repeated coordinates. The covariance uses a backward response to the live cloud. In the [sign calculation](section-gaussian.md#a-check-where-the-correction-changes-the-answer), identical rank dynamics give variances $11/8$ with retention and $5/8$ with refresh at $\log 2$. Matching the clock cannot identify the posterior variance.
* A [superpolynomial upper tail](../../ParticleSectionHigherIndex.lean) beyond one fixed horizon, together with consistency, supports [all fixed mixed moments](SectionHigherTargets.lean) of the scaled reports for a nonnegative bounded score of positive mean. Both strict searches qualify, with a fixed positive margin for deadlines. This includes actual scaled covariance on one row.
* For a [growing pool](growing-laws.md) the full prior and specified flags admit $m_N/N\to\infty$ for weak transfer and $m_N/N^2\to\infty$ for actual first and second moments. With arbitrarily small sections, [one sufficient choice](../../ParticleSectionHigherSize.lean) is $\lfloor N^{d+1}\exp((\log N)^{3/4})\rfloor$. A disagreement probability $o(N^{-d})$ pays for products of degree at most $2d$, since a bounded report scaled by $\sqrt N$ costs $O(\sqrt N)$ on disagreement. These are sufficient rates. [Fixed finite pools](../../ParticlePoolRepresentation.lean) have separate results on stable sections. A fixed pool with an arbitrary shared auxiliary remains a useful open test.

## 5. Where general adaptation still fails

**Theorem A is partly realised.** [Follows.common](../../ParticleMenuTracking.lean) gives a common polygonal record and moving-cut law. [The selector](../../ParticleAdaptiveRows.lean#L19) sees the cloud, index and fresh deletion order before the parent draw. The proof uses a [common envelope](../../ParticleAdaptiveRecords.lean#L39), [one walk family covering every choice](../../ParticleAdaptiveOrbit.lean#L26) and [tracking in probability at almost every time](../../ParticleMenuLocal.lean#L28). No tracking rate is imposed there. Arbitrary extra history and general cut-dependent transitions are still outside this interface. The [envelope obstruction](../../ParticlePoolObstruction.lean) explains why exact sections needed a separate argument.

**A test of the hypothesis, on paper.** The [adaptive bit example](adaptive-selection-example.md) has frozen strict-cut balance and uniform $N^{-1/2}$ convergence to copying, yet a strictly positive limiting lower bound for the scaled mean of a centred total. Its physical family fails the [polynomial covering requirement](../../ParticleAdaptiveWords.lean#L23) for a concrete reason. Fix $N-1$ distinct survivor ranks below one victim. Varying the bits gives $2^{N-1}$ distinct choices of the singleton ranks to flip. For any two choices, test the bit at a zero-bit seed at a rank in their symmetric difference. The frozen transition means differ by $N^{-1/2}$. A ball of radius $K/\sqrt{j+1}$ covers at most one choice when $j+1>4K^2N$. Taking $j$ of order $N$ contradicts the allowed $(j+1)^r$ centres for fixed $K,r$. This tests the exhibited family. Any weaker replacement hypothesis must still exclude the resulting bias.

**Keep the live restriction.** [Completed totals](../../ParticleAdaptiveMarkedLaw.lean) use integrated shell cancellation for bounded measurable marks. For a live mark equal to the indicator of the strict cut at the observation time, the [limiting fluctuation](extension-review.md#2-the-mechanism-worth-generalising) can be $\min(0,U)$ with $U$ nondegenerate Gaussian. Its atom at zero rules out a universal Gaussian live theorem. Retain continuous shell means for that conclusion.

**Theorem B remains open.** A proof needs an expansion of the conditional newborn law, including any memory fluctuation and deterministic bias. The summed residual must vanish after propagation to terminal tests. Conditional covariance must include parent randomness and any choices shared across a batch. Retain the [sharp batch test](../../ParticleWideSharp.lean#L32) with its exact quantifiers. For a fixed reversible schedule, positive horizon, vanishing batch fraction and discrete centring, the record law for every bounded Borel list holds exactly at widths $O(\sqrt N)$.

The [kernel programme](extension-review.md#4-kernel-programme) now has exact conditional redraws and several physical ellipsoids. Stepping out and shrinking a slice bracket, smoothed differential evolution from live donors, direct draws from a [union of covering balls](coverage-balls.md) and reflected HMC still require their own proofs. The most informative next test for A is a smooth donor difference with symmetric jitter on a compact target. It tests the empirical choice of donors even when each frozen move is reversible.

## 6. Adaptive inference and shrinking tolerances

The [original stopped clause](AdaptiveJointTargets.lean#L202) gives existence, consistency and a scalar evidence CLT. Subsequent [total](../../ParticleAdaptiveZeroMoments.lean#L128) and [ratio](../../ParticleMenuRatioMoments.lean#L77) moment lemmas do more. In [ProgressCheck](ProgressCheck.lean), the latter accepts [the original row bounds](../../ParticleRawLiveMoments.lean#L135). For fixed $\kappa,\delta>0$ and every bounded measurable observable $u$, this proves [the full scalar report](../../ParticleMixRare.lean#L26) for $T_J(Lu)/T_J(L)$ centred at $\pi(Lu)/\pi L$. The [index identity](../../ParticleAdaptiveZeroHit.lean#L142) is pointwise and the original row [hits on every stream](../../ParticleRawStop.lean#L114). The variance is common to fit and oracle and may be zero.

The [more general check](ProgressCheck.lean#L12) allows the stopping and weighting payoff $f$ to be bounded, nonnegative and positive exactly on an initial rank interval of positive mass up to null sets. It keeps the model's ranking and uses index zero on a miss. This gives a posterior moment statement even with structural zeros. It makes no every-stream hit claim in that generality.

**Two deductions to formalise.**

1. At a single common hit, apply the scalar bounded total law to all linear combinations of totals and effective marks $L(u-\Pi u)/Z$, where $Z=\pi L$. Denominator consistency gives the linearisation. Cramér–Wold gives the vector law and the marginal square bounds with moment convergence give uniform integrability of products. This would supply joint actual covariance, including singular contrasts.
2. At the smooth likelihood crossing $t$, use the [joint time calculation](extension-review.md#6-shortest-route-to-an-adaptive-inference-result). For observed time minus fluid time, the predicted limit of $\sqrt N(J/N-t)$ is
   $[(1+\delta)r_t V^L_t-\delta\mathcal E_t]/[(1+\delta)r_tG(r_t)]$,
   where $r_t=e^{-t}$, $G$ is the likelihood quantile, and $V^L,\mathcal E$ are the live mean and completed evidence fluctuations. The strict gap overshoots by at most $(2+\delta)/N$ for $0\le L\le1$. Time moments additionally need tail bounds beyond the fixed horizon.

A usable adaptive standard error still requires pair and family estimates for the [seed log](inference.md). The one-particle limit alone cannot justify the ancestral covariance estimate. Check constants, repeated observables, positive and zero variance, and a nearly singular fit.

For **shrinking tolerance**, the [fixed Gaussian evidence pivot](../../ParticleLatePivot.lean#L20) works at every positive deterministic rate tending to zero. In the [time fit](time-fit.md) for $d\ge4b$, all-rate upper-tail calibration coexists with an eventual positive lower bound on $N\delta_N$ for the actual bias and variance comparison. These results use the original single-peak geometry. For multiple or flat peaks, anisotropic losses or maximum manifolds, start with two equal peaks having a common rank law. Compare retained and refreshed mode labels. Prove the mass–height relation, a transition bound and a probability of mode loss separately before claiming late inference.

## Recommended proof order

1. **Close the latest handoff.** Require actual moments for the original increasing-score numerator and ratio at a fixed deadline past the crossing. Test $\gamma=3/8$ with a fair sign, where the weighted mark has infinite fourth moment. Then cover the uncapped search and deadlines with a positive margin. Keep one variance per statistic across selectors.
2. **Separate the two remaining tail mechanisms.** Under $L=z$ with $u=x^\gamma$ and $1<\gamma<3/2$, large weighted marks enter early deletions. Under [unbounded evidence](weighted-moment-review.md#a-separate-test-for-unbounded-evidence) $L=z^{-\beta}$, $0<\beta<1/2$, the gap itself changes. Prove a fixed-deadline result in each case before making claims about late hits.
3. **Start the equal-peak test under priority 5.** For the longer-term inference programme, first package joint bounded reports and the time law, then tackle the adaptive seed log. Use the selection counterexample and the sharp width criterion as tests of A and B throughout.

## Verification and reproducibility

I ran the [handoff checks](next-session.md#recheck-from-the-project-root) against the working tree based on `1acc540`, using the local Lake cache. The default build passed 6,767 jobs with the existing unused `hH` warning in `ProofPlan.lean`. All 18 target files, `TimeClosure.lean` and the full public example file passed. The public import check covered 11,165 declarations. The compiled audit covered 29,264 declarations in 2,732 local modules, including 21,861 declarations in 2,258 particle modules. It found only `propext`, `Classical.choice` and `Quot.sound`. Both new review theorems had the same axiom set.

All 34 numerical tests and seven existing deterministic suites passed. Both split-window summaries and both clock archives matched byte for byte after regeneration in temporary storage. The additional [finite check](check_moment_review.py) exercises the proposed conditioning argument. It cannot establish asymptotic rates. Independent Claude Opus 5.5 reviews covered selected statements and the paper argument. They did not audit the whole library.

**Reproducibility risk.** At review time 588 top-level Lean modules listed in the working Lake configuration and 16 target files were untracked. The checked commit alone cannot reproduce the current proof inventory. Preserve the source files, build configuration, public imports, tests and guides together and check a clean checkout before treating a commit as the verified baseline.

Run the two additional review checks from the project root after the build.

~~~sh
lake env lean research/particle-landscape/ProgressCheck.lean
python3 -B research/particle-landscape/check_moment_review.py
~~~
