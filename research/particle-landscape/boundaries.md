# Plateaus, mode loss and the limits of fixed-horizon theory

[Research map](README.md) · [Threshold theorem](thresholds.md) · [Changing the proposal](adaptation.md) · [Genealogies](genealogy.md)

[P1](#p1-finite-states-with-a-persistent-uniform-coordinate) handles finite priors. [P2](#p2-transfer-with-agreement-on-a-set-of-full-probability) gives a sampler and Gaussian laws for standard Borel targets with arbitrary score atoms. The [occupancy results](#finite-state-occupancy-at-a-bin-edge) concern fixed and [shrinking regions](#m2-shrinking-regions-and-small-gaussian-moves). The [shrinking-tolerance law](#shrinking-tolerances) controls the clock and evidence as the tolerance tends to zero. The [growing-horizon results](#growing-horizons-and-shrinking-tolerance-studentization) give explicit consistency rates and G3 evidence pivots at every shrinking rate for the original Gaussian walk.

## Four treatments of a plateau

| Source | What happens to equal scores | What can be reused |
|---|---|---|
| [Walter (2015), Propositions 2.6–2.7 and 2.11–2.12, Algorithm 1 and Theorem 2.13](https://www.numdam.org/item/10.1051/ps/2015017.pdf) | Atoms yield Bernoulli or geometric count terms for the two ideal conditional walks. The modified procedure restores Poisson sampling. | Check both strict and non-strict events and identify which probability a report estimates. The ideal draws assumption matters. |
| [Fowlie, Handley & Su (2021), Table 1 and Algorithm 2](https://academic.oup.com/mnras/article/503/1/1199/6157754), [text](https://arxiv.org/pdf/2010.13884#page=5) | Evacuate all points on a plateau, reducing the live count before replenishing. | This changes the shrinkages and the event law. It calls for its own analysis if one wants that implementation. |
| [Salomone et al. (2025), `5 and (20)](https://doi.org/10.1093/jrsssb/qkaf015), [author version](https://arxiv.org/html/1805.03924v8) | Auxiliary uniforms order duplicates at empirical quantiles in a population SMC algorithm. | Specify when uniforms are drawn, held, copied and compared. The one-slot proposal below retains its own auxiliary coordinate through rejections. |
| [Latz, Schneider & Wacker, Lemma 2.3 and Hypothesis 2.5](https://doi.org/10.1137/23M1607842), [accepted text](https://pure.manchester.ac.uk/ws/portalfiles/portal/346917903/AAM_SISC_Nested_Sampling_for_Rare_Event_Estimation.pdf#page=13) | Separate the one-dimensional integration representation from the approximation to shrinkage on plateaus. | A change of variables for evidence does not in itself validate a stochastic quadrature rule. Their shrinkage hypothesis needs separate justification. |

### P1. Finite states with a persistent uniform coordinate

**Proved in Lean.** Import [`ParticleExtensions`](../../ParticleExtensions.lean) and open `ParticleReview.Plateau`. With `w : Weights m`, a positive number of attempts `ht : 0 < t` and `T : Fin t → w.Transition`, use [`w.finiteStateCLT ht T`](../../ParticlePlateauLaw.lean). This gives a single simulator for all fixed horizons $H\ge0$ and finite lists of signed state marks. [Examples](CheckExtensions.lean) include a tied score with a zero final payoff, the one-state case and repeated rejections.

**What the sampler does.** Order the states by decreasing score $\ell_i$, breaking score ties in a fixed order. Give state $i$ positive prior mass $p_i$ with $\sum_i p_i=1$. Write $a_i=\sum_{j<i}p_j$. The live particle is a pair $(i,u)$ with $u\in[0,1)$, and its rank is
$$
 q(i,u)=a_i+p_i u.
$$
Initialize independently with the state prior and an independent uniform coordinate. At each event delete the largest rank, using the first tied label in a fresh uniform permutation. Choose a uniform surviving label. For each attempted move use its own matrix $K$ with $p_iK(i,j)=p_jK(j,i)$. Propose $j$ from row $i$ and a fresh independent coordinate $u'$, even when $j=i$. Accept exactly when $q(j,u')<q_{\rm victim}$. On rejection [keep the entire current pair](../../ParticlePlateauUpdate.lean). A fully rejected child copies its seed, so ties in rank still require the permutation. The likelihood for comparisons is $1-q$. Original scores enter the payoff and the choice of state order. A strict test on the original scores could reject moves the rank test accepts.

**The lift and the explicit draw.** The [half-open bins](../../ParticlePlateauBins.lean) give a [measurable equivalence](../../ParticlePlateauBinInverse.lean) including rank zero and every internal endpoint. [`map_rank` and `map_decode`](../../ParticlePlateauBinLaw.lean) identify both prior laws. The [flux](../../ParticlePlateauKernel.lean) between bins $i,j$ is $p_iK(i,j)\,du\,du'$. Its symmetry allows reducible matrices. The explicit [`Transition.draw`](../../ParticlePlateauSimulatorDraw.lean) reads only the uniform component of the noise block. This [one uniform](../../ParticlePlateauSimulatorFormula.lean) selects a positive row entry by cumulative sums and the rescaled position in that interval supplies $u'$. [The joint law](../../ParticlePlateauSimulatorRow.lean) is the required product. An identity state matrix refreshes the coordinate on an accepted attempt. It differs from copying the entire particle at every attempt.

The [plane witness](../../ParticlePlateauWitness.lean) has density $e^{-\lVert x\rVert^2}/\pi$ and potential $\lVert x\rVert^2$. [`exists_presentation`](../../ParticlePlateauRank.lean) uses the inverse rank as the quantile into the pair space. The reversible realization gives the limit from iid initialization. [`exists_simulator`](../../ParticlePlateauSimulator.lean) encodes any supplied measurable draw on that attempt space with the prescribed law at every seed. The [walk induction](../../ParticlePlateauWalk.lean) and [event induction](../../ParticlePlateauSequence.lean) prove equality of the whole labelled sequence laws, including orders and survivor indices. [`targetTotalAt_law_of_realizes`](../../ParticlePlateauSequenceLaw.lean) and [`evidenceLaw_transfer`](../../ParticlePlateauTransfer.lean) pass to the explicit simulator. Both realizations use the same smooth witness. Full-probability agreement alone belongs to P2.

**Evidence and covariance.** With $N=n+2$, $k=\lfloor NH\rfloor$, $v_j=e^{-j/N}$, deletion $D_j$ and post-event live mean $L_k^N$, [`estimate`](../../ParticlePlateauEvidence.lean) is
$$
 Z_N(g)=\sum_{j=1}^k (v_{j-1}-v_j)g(D_j)+v_k L_k^N(g).
$$
For any fixed list $g$, including $\ell$ and $\ell f$ with signed $f$, [`EvidenceLaw`](../../ParticlePlateauEvidence.lean) gives a joint centered Gaussian limit of $\sqrt N(Z_N(g)-\sum_i p_i g_i)$, all mixed moments, vanishing scaled bias and convergence of $N$ times actual covariance. Constant coordinates have [zero error on every row](../../ParticlePlateauEvidence.lean) and [zero limiting covariance](../../ParticlePlateauLaw.lean) with every other coordinate. [`evidenceCov`](../../ParticlePlateauEvidence.lean) uses target operations and includes initialization. [`evidenceCov_eq`](../../ParticlePlateauCovariance.lean) shows that changing the realization preserves this formula.

For the clock formula, index the states by $0,\ldots,m$. Put $b_j=-\log a_{j+1}$ and $d_j(g)=g_j-g_{j+1}$ for $j<m$. [`finiteStateClockCLT`](../../ParticlePlateauLaw.lean) requires $b_j<H$ only where some mark jumps. On simultaneous success the [exact identity](../../ParticlePlateauPayoffClock.lean) is $Z_N(g)=g_m+\sum_j d_j(g)v_{J_{b_j}}$. The clearing deletion is outside the cut, even at the cap. On a miss [the cut total](../../ParticlePlateauPayoffTotal.lean) includes a correction from its terminal live fraction. The [row $L^2$ comparison](../../ParticlePlateauPayoffGap.lean) controls misses and the difference from product weights. If $K(b,c)$ denotes the limiting covariance of the two root-scaled **times**, the [two-slot formula](../../ParticlePlateauClock.lean) is
$$
 \sum_{i,j} d_i(g)d_j(f)\,a_{i+1}a_{j+1} K(b_i,b_j).
$$
The [time fluctuations](../../ParticleCovariance.lean) are the negatives of the strict unit record fluctuations, so the two signs cancel in `reportCov_time_time`. [`survivalCov`](../../ParticlePlateauPayoffReport.lean) includes both survival factors. [`simulator_clocks`](../../ParticlePlateauLaw.lean) works with any reversible reference on the same attempt space. Uniqueness of the limiting actual covariance makes the answer independent of that choice. Equal neighboring scores give a zero jump for the score itself. A marked payoff may jump there. Ordering tied states is a modelling choice. The theorem does not identify the variances from different orderings or cover simultaneous evacuation of a plateau.

### P2. Transfer with agreement on a set of full probability

**Proved in Lean.** Import `ParticleExtensions` and open `ParticleReview`. Let $(E,\pi)$ be a standard Borel probability space, $L:E\to\mathbb R$ a measurable score, and $K_1,\ldots,K_T$ a fixed nonempty ordered list of Markov kernels, each reversible for $\pi$. [`RandomRank.scoreCLT`](../../ParticleRandomRankCLT.lean) constructs one sampler and one reference schedule for every fixed horizon and finite list. No density, attained maximum or irreducibility is required.

**The sampler.** Adjoin an independent uniform $U$ and assign
$$
 z(x,u)=\pi\{L>L(x)\}+u\,\pi\{L=L(x)\}.
$$
Smaller ranks are better. [The rank is uniform](../../ParticleRandomRankLaw.lean) by the reflected [distributional transform of Rüschendorf (2009)](https://doi.org/10.1016/j.jspi.2009.05.030). The proof [brackets each interior probability](../../ParticleRandomRankQuantile.lean) by strict and closed score tails and [integrates the appropriate fraction](../../ParticleRandomRankSlice.lean) of the intervening atom. Delete a maximal rank using fresh priority among ties. Pick a uniform surviving label. At attempt $i$, propose from [the product of $K_i(x,\cdot)$ and a fresh uniform](../../ParticleRandomRankKernel.lean), including when the proposed state is $x$. Accept strictly below the deleted rank. Rejection keeps both coordinates of the current state.

**Comparing scores directly.** [`rank_lt_iff` and `rank_eq_iff`](../../ParticleRandomRankOrder.lean) hold for every pair on one set of full probability. Remove the endpoints of the uniform interval and the countably many ranks equal to an upper tail at a rational score. A rational between distinct scores then separates their ranks. For equal scores the smaller auxiliary coordinate wins precisely on a level of positive prior mass. At a zero-mass level the two ranks agree. An identity proposal can produce this tie even for an atomless score law. [`distinct_coordinates_tie`](../../ParticleRandomRankAtomless.lean) explains why breaking every tie by the auxiliary coordinate would change the comparison. Use [full lexicographic order](../../ParticleRandomRankRunScore.lean) when almost every score belongs to an atom. For atomless scores [`atomlessCLT`](../../ParticleRandomRankCLT.lean) works on $E$ alone.

**Transfer.** The earlier [`RankPresentation`](../../RankPresentation.lean) requires pointwise agreement. [`Conull.Presentation`](../../ParticleConullBase.lean) allows exceptional seeds. [The normalized angle](../../ParticleConullPlane.lean) of the plane witness is uniform and independent of the prior mass. Use it to [sample the target conditional on rank](../../ParticleConullEncode.lean). Then [disintegrate the smooth prior given this encoding](../../ParticleConullLift.lean) and lift each proposal at its destination. The constructed draws have the prescribed kernel at every seed. The smooth and target runs agree after encoding almost surely from iid initialization.

[Invariance](../../ParticleConullStable.lean) supplies a conull set from which every proposal stays in the set almost surely. Iterate the condition to every finite depth and intersect. This deals with singular kernels, including diagonal mass. [Walk](../../ParticleConullWalk.lean) and [event induction](../../ParticleConullRow.lean) give simultaneous agreement at every completed index. [Alternative measurable draws](../../ParticleRandomRankRunPatch.lean) need the correct law only at prior-almost every seed. [Every attempted point](../../ParticleRandomRankRunTrace.lean), including rejected candidates, is covered. [`orderedJointCLT`](../../ParticleConullImplementation.lean) passes the finite-list law to an implementation using a comparator agreeing on that set. These claims concern the row law. Agreement can fail from a deliberately supplied exceptional seed.

| Public call | Scope |
|---|---|
| [`Conull.rankedCLT`](../../ParticleRandomRankCLT.lean) | Start with any measurable uniform rank. Ordinary bounded Borel records, the four capped strict reports and completed signed totals have a joint Gaussian limit, all mixed moments, scaled bias and actual covariance. |
| [`P.supportedJointCLT`](../../ParticleConullNative.lean) | The [native covariance](../../ParticleConullCovariance.lean) uses the target prior, rank and kernels. Ordinary records must vanish outside their terminal strict cut for this formula. [The lifted formula](../../ParticleConullTransfer.lean) allows unrestricted bounded Borel records. |
| [`RandomRank.evidenceCLT` and `evidencePathCLT`](../../ParticleRandomRankEvidence.lean) | Bounded signed marks on $E$ have centre $\int g\,d\pi$. Take $g=L$ for bounded scores, including zeros. The comparison score $1-z$ never replaces the payoff. Totals alone allow $H\ge0$. |
| [`P.nativeJointPathCLT`](../../ParticleConullPathJoint.lean) | Joint strict reports and totals on $[0,B]$ with cap $H>B$. The raw vector in $J_1$ and uniform polygons share a continuous Gaussian limit with mixed path moments. Scaled biases and actual covariances converge uniformly. |
| [`RandomRank.stoppedScoreCLT`](../../ParticleRandomRankStopped.lean) | Bounded strictly positive score and fixed $\delta>0$. Unique crossing, first strict hit, index consistency and the evidence CLT with bias and variance. [`Conull.jointStopped`](../../ParticleConullStopped.lean) includes several payoff stops, signed marks and fixed reports. [Alternative draws](../../ParticleConullStopTraceLaw.lean) and [direct score comparison](../../ParticleRandomRankOrdered.lean) are allowed. |

[Public examples](CheckExtensions.lean) · [Proof record](next-session.md#general-scores-and-shrinking-tolerances)

## Mode loss, selection and growing horizons

[Buchner, *Mode Collapse in Nested Sampling*, 2026 preprint, sections 2.1–2.7 and (2)–(4)](https://arxiv.org/pdf/2606.22929#page=4) models a neutral occupancy process without substantial rediscovery. For a uniform victim independent of a uniform parent from all $N$ slots, each direction has probability $i(N-i)/N^2$. Excluding the victim changes this to $i(N-i)/(N(N-1))$ under uniform deletion and inherited colour. Physical deletion depends on rank, and mutation can change mode. Occupancy alone generally loses the information needed for a Markov recursion. The [genealogy review](genealogy.md) explains why extinction of an initial ancestor also differs from disappearance of a region.

| Nearby process | What changes relative to one-slot NS |
|---|---|
| [Journel, Lelièvre & Reygner (2025), `2.3.1, Assumption 2, Theorem 3](https://doi.org/10.30757/ALEA.v22-33), [text](https://arxiv.org/pdf/2407.02054#page=7) | Condensation under fast killing on a countable space uses a large killing rate relative to population and controlled rate variation. There is no direct identification of that scaling with a small remaining likelihood mass. |
| [Berestycki, Brunet, Nolen & Penington (2022), Theorem 1.1](https://doi.org/10.1214/22-AOP1578), [text](https://arxiv.org/pdf/2006.06486) | Brownian bees remove the furthest particle and have a free-boundary limit. Living particles diffuse between branching events. In static NS survivors stay put, so a historical record determines the empirical boundary. |
| [Atar, Mytnik & Wolansky, 2026 preprint, Theorem 1.5](https://arxiv.org/pdf/2601.21054#page=4) and [Atar, Mytnik & Schickentanz, 2026 preprint, abstract](https://arxiv.org/abs/2611.26579) | Removal acts on the densest site or region. The former takes a population limit then a mesh limit. The latter studies simultaneous scaling. Extreme *density* and extreme *fixed score* produce different boundaries. |
| [Higson et al., dynamic NS, `4 and Algorithm 1](https://doi.org/10.1007/s11222-018-9844-0), [text](https://arxiv.org/pdf/1704.03459#page=6) and [Brewer et al., diffusive NS](https://doi.org/10.1007/s11222-010-9198-8), [text](https://arxiv.org/pdf/0912.2380#page=3) | Allocating extra live points over selected levels changes population, weights and noise. Revisiting looser constraints changes the monotone record identity itself. Both need new row definitions. |

**[M1 is proved](../../ParticleOccupancy.lean).** Under the scheduled hypotheses of [A1](thresholds.md), fix a Borel region $A$ with $\mu_s(A)\ge c>0$ for $0\le s\le H$. For every $b<c$ and every positive integer $p$, `occupancy_depletion_bound` gives
$$
 \Pr\left(\exists k\le\lfloor NH\rfloor:\ L_k^N(1_A)\le b\right)
 \le C_{p,H,A,S,M,b,c}N^{-p/2}.
$$
At the grid time $s=k/N$ the event forces a root-scaled error of at least $(c-b)\sqrt N$. Apply [the live supremum moment bound](../../ParticleLiveMoments.lean#L108) before Markov's inequality. `occupancy_empty_bound` takes $b=0$. The constant need not remain bounded as $c-b$ decreases to zero. To study genuinely separated likelihood peaks use [P1](#p1-finite-states-with-a-persistent-uniform-coordinate) or P2, since the original strongly convex potential has connected sublevels.

### Finite-state occupancy at a bin edge

For the P1 sampler the [fluid fraction](../../ParticlePlateauOccupancyFluid.lean) of state $i$ at $s$ is $\max(0,\min(p_i,e^{-s}-a_i))/e^{-s}$. Fix $H\ge0$ and write $k=\lfloor NH\rfloor$. The following bounds hold for every realization, including the explicit simulator. Each $O(N^{-p/2})$ bound holds for every positive integer $p$ at fixed parameters.

| Position of the left edge | Conclusion |
|---|---|
| $a_i<e^{-H}$ | [`state_empty_bound`](../../ParticlePlateauOccupancy.lean) bounds the probability of absence at **any** completed index through $k$ by $O(N^{-p/2})$. The depletion bound allows any fraction strictly below $\min(p_i,1-a_i e^H)$. |
| $a_i=e^{-H}$ | [`state_edge_limit`](../../ParticlePlateauCritical.lean) gives probability tending to $1/2$ for absence **at** $k$. The [same limit](../../ParticlePlateauLoss.lean) holds for any absence through $k$. |
| $a_i>e^{-H}$ | [`state_survival_bound`](../../ParticlePlateauOccupancyTail.lean) bounds the probability that state $i$ or any state of larger index appears at **any** index from $k$ onward by $O(N^{-p/2})$. |

**A state can disappear only once.** If state $i$ is present, its last label can be deleted only when the maximum rank lies in its bin. If the replacement leaves that bin empty, the maximum is then strictly below $a_i$ and can never rise. [`state_empty_iff_endpoints`](../../ParticlePlateauLoss.lean) proves that absence anywhere in a closed interval of completed indices is equivalent to absence at one of the two endpoints. Discovery after initial absence is possible. [`state_edge_ever_limit`](../../ParticlePlateauLoss.lean) uses the bound $(1-p_i)^N$ for the extra probability over terminal absence.

At equality, the chance of any larger index at $k$ is smaller than every fixed inverse power. Otherwise terminal absence is exactly strict clearance at $H$. Use [the time capped at $H+1$](../../ParticlePlateauEdge.lean), so the test $J/N\le H$ includes success at $k$ and excludes the fallback. The [scalar clock](../../ParticlePlateauTime.lean) has a nondegenerate Gaussian limit. For every prior-reversible schedule and $H>0$, [`clock_variance_lower`](../../ParticlePlateauPositive.lean) gives the lower bound $(1-e^{-\delta})/4$ with $\delta=\min(H,e^{-2H}/4)$. The initial response has mean one and magnitude at most $1/2$ on a prior band of mass $1-e^{-\delta}$. The birth variances are nonnegative. [Gaussian symmetry and continuity](../../ParticlePlateauMedian.lean) give the half limit without a no-ties assumption on the finite rows.

### M2. Shrinking regions and small Gaussian moves

**Initial absence and permanent misses.** For a sequence of finite priors and sets of whole states of mass $a_N$, [`initial_absence_exact`](../../ParticlePlateauInitial.lean) gives $(1-a_N)^N$. This tends to $e^{-\lambda}$ when $Na_N\to\lambda<\infty$, and tends to zero exactly when $Na_N\to\infty$, including oscillating sequences. For the whole-particle pure-copy schedule on the smooth model and strict rank cut $a_N=e^{-b_N}$, $b_N\ge0$, the [permanent miss probability](../../ParticleUncappedCopyExact.lean) has the same [limit](../../ParticlePlateauRarity.lean) and [criterion](../../ParticlePlateauInitial.lean). Initial absence alone does not imply permanent absence under general proposals.

**The original Gaussian sampler.** At a completed index $\tau$ with current maximum mass at most $a=e^{-b}$, $b\ge1$, count all accepted attempts in births $\tau+1,\ldots,\tau+m$. [`Rare.stoppedCount_bound`](../../ParticleRareStopped.lean) bounds the integral of this count on any event $A$ known at $\tau$ satisfying the mass condition by $\Pr(A) C T m a$. The proof uses the [uniform proposal estimate](../../ParticleE2Volume.lean) at each [primitive attempt](../../ParticleRareAttemptsBound.lean), [fresh event conditioning](../../ParticleRareHistory.lean), monotonicity and summation over the [window](../../ParticleRareWindow.lean) and the disjoint slices $A\cap\{\tau=k\}$. The constant depends only on the fixed model.

[First entry](../../ParticleRareEntry.lean) includes equality and time zero. Its probability is positive on each row, so the [conditional limit](../../ParticleRareLimit.lean) is well defined even if entry becomes rare. When $Na_N\to0$ and $m_N=O(N)$, conditional on ever reaching that mass, the probability of zero acceptances over the next $m_N$ births tends to one. More generally $m_N a_N\to0$ suffices for $b_N\ge1$ eventually. Each of these births [copies its chosen survivor](../../ParticleRareWindow.lean). This gives neither a common-ancestor time nor a Gaussian approximation on growing horizons. The [family estimate](#largest-initial-family-through-the-stop) below handles a logarithmic horizon. The [record bound](#explicit-horizon-bounds) gives a separate logarithmic range for consistency.

## Shrinking tolerances

**Clock, remaining weight and evidence.** Write $v_k=e^{-k/N}$, $D_k$ for the sum of the first $k$ deletion likelihoods with widths $v_{j-1}-v_j$, $A_k$ for the post-replacement live mean of $L$, and $\widehat Z_k=D_k+v_kA_k$. The true evidence is $Z=\int L\,d\pi$. For $\delta>0$ set $K=K(\delta)=\min\{k\ge1:v_kA_k<\delta D_k\}$. The strict inequality matters at equality.

For the smooth likelihood and any fixed prior-reversible schedule, [`Shrinking.uniform_bound`](../../ParticleShrinkingLaw.lean) proves the following. For each $\varepsilon>0$ there is an $\eta>0$ such that for every positive integer $p$ and all sufficiently large $N$, the outer probability that **any** $0<\delta<\eta$ on the row has
$$
 \max\left\{\left|v_K/\delta-Z\right|,
 \left|K/N+\log\delta+\log Z\right|,\left|\widehat Z_K-Z\right|\right\}
 \ge\varepsilon
$$
is at most $C_p N^{-p/2}$. Constants can depend on the accuracy and model. The same conclusion holds for the [P2 sampler](../../ParticleRandomRankShrinking.lean) with $0<L\le1$ everywhere and $\pi\{L>1-\varepsilon\}>0$ for every $\varepsilon>0$. This includes a top plateau and an unattained top. The normalization matters because the limiting remaining weight divided by tolerance is the evidence in units of the peak score.

**No restriction on the speed of decrease.** For any deterministic $\delta_N>0$ tending to zero, the smooth [deterministic crossing](../../ParticleShrinkingCentre.lean) satisfies $t_N+\log\delta_N\to-\log Z$. [`crossing_bound`](../../ParticleShrinkingLaw.lean) gives $K(\delta_N)/N-t_N\to0$ in probability with the same bounds at fixed accuracy. [`gaussian_stopping`](../../ParticleShrinkingGaussian.lean) uses the original sampler's actual `stopIndex` and `reportedEvidence`. These are consistency statements. For fluctuations see [the uncapped evidence pivot](#the-uncapped-evidence-pivot) below.

**Proof.** For a signed mark bounded in absolute value by $B$, the difference between **any** two completed totals at indices $j\le k$ is at most $2Bv_j$. The intervening widths and the final remainder together weigh $v_j$. Choose a fixed horizon large enough for the desired accuracy, then use the [fixed-horizon supremum moments](../../ParticleShrinkingTotal.lean) up to that horizon. This gives every polynomial bound over the infinite run, also [on the target row](../../ParticleConullShrinkingTotal.lean).

Every past deletion has likelihood at most every current live likelihood, [almost surely for P2](../../ParticleRandomRankShrinkingOrder.lean). Hence $D_k\le(1-v_k)A_k$. At the first hit this gives $v_K<\delta/(1+\delta)$. The [previous and current comparisons](../../ParticleShrinkingIndex.lean) give
$$
 v_1D_{K-1}\le v_K/\delta < D_K/A_K .
$$
The previous inequality includes $K=1$ since $D_0=0$. One [strict clearance](../../ParticleShrinkingLive.lean) ensures all subsequent live means exceed $1-\varepsilon$ with high probability. In P2 use a [positive upper tail](../../ParticleRandomRankPeak.lean) and [prior-almost-sure control of all labels](../../ParticleConullShrinkingLive.lean). The [two-sided estimate](../../ParticleShrinkingSqueeze.lean) uses $v_1v_{K-1}=v_K$ so no error depends on the number of events. The same two exceptional events work for all the tolerances in the interval. Taking a logarithm near $Z>0$ gives the clock.

**Further consequences on the smooth row.** The [normalized posterior means](../../ParticleShrinkingPosterior.lean) of bounded Borel marks are consistent uniformly over completed indices, including [positive tolerances chosen from the data](../../ParticleShrinkingPosteriorStop.lean). The [infinite signed deletion sum](../../ParticleShrinkingInfinite.lean) converges absolutely on every stream and is consistent in every positive integer $L^p$. Its [distance from the stopped completed total](../../ParticleShrinkingInfiniteStop.lean) is bounded pathwise by $2B\delta$. At $\sqrt N\,\delta_N\to0$ the difference vanishes on the root-$N$ scale, uniformly over input streams.

## Growing horizons and shrinking-tolerance studentization

Import [`ParticleExtensions`](../../ParticleExtensions.lean) and open `ParticleReview.Shrinking`. Here $N=n+2$, $T$ is fixed, and the schedule is prior-reversible. All observations use the original row. The distinction between the ranges matters.

| Observable | Range proved | Conclusion |
|---|---|---|
| Historical records, live means and current mass | $0\le t\le c\log N$, $0\le c<1/(8\cdot 2^T+14)$ | [Quantitative consistency](#explicit-horizon-bounds) |
| Scheduled paths and physical clock | A deterministic upper endpoint diverging at unspecified speed | [Gaussian approximation and clock pivot](#gaussian-approximation-on-growing-intervals) |
| Smooth evidence for the original Gaussian walk | Every deterministic positive $\delta_N\to0$ or $H_N\to\infty$ | [CLT and G3 studentization](#the-uncapped-evidence-pivot) |
| Bounded Borel totals for the original Gaussian walk | Finite mixtures of diverging horizons, shrinking stops and infinite sums | [Joint CLT, actual covariance and fitted contrasts](#joint-late-totals) |
| Physical stopping time | Every shrinking tolerance with correction, universally without correction iff $d<4b$ | [Sharp CLT and polynomial threshold](#the-physical-stopping-time) |
| Gaussian posterior contrasts | Different late indices with a common fit | [Joint CLT, actual variance and G3 pivot](inference.md#posterior-contrasts-at-the-strict-stop) |
| Largest live Gaussian founder through the stop | Negligible iff $N\delta_N\to\infty$ | [Upper bound and converse](#the-sharp-gaussian-family-criterion) |
| Visit to mass below $a_N$ | Likely iff $N a_N\log(1/\delta_N)\to\infty$ | [Entry and occupancy](#visiting-a-shrinking-peak-region) |
| Fixed marks constant near the peak | Every $H_N\to\infty$ or positive $\delta_N\to0$ | [Record and total CLTs, G3 pivot for nonzero variance](#marks-constant-near-the-peak) |

### The uncapped evidence pivot

Fix the smooth model and the original Gaussian walk. For **every deterministic $\delta_N>0$ tending to zero**, evaluate $Y_N=\widehat Z_{K(\delta_N)}$ and the G3 variance fit $\widehat V_N$ through the same first strict stop. This includes $\delta_N=N^{-c}$ for any $c>0$, exponential decay and nonmonotone sequences. With $w_N=\operatorname{Var}(Y_N)$ and $s_N=\sqrt{\widehat V_N}/\sqrt N$, [`shrinking_studentization_all M hδ hd`](../../ParticleLatePivot.lean) gives
$$
 \frac{\widehat V_N/N}{w_N}\xrightarrow{p}1,
 \qquad \Pr(\widehat V_N\le0)\to0,
 \qquad \frac{Y_N-Z}{s_N}\Rightarrow\mathcal N(0,1).
$$
The same standard normal limit holds for $(Y_N-Z)/\sqrt{w_N}$ and $Y_N(\log Y_N-\log Z)/s_N$. The live remainder is included. Every child inherits the founder of its seed, even after moving. The proof uses no cap or independence between numerator and fit.

Let $t_N$ be the time at which the deterministic remainder equals $\delta_N$ times the deterministic dead sum. [`shrinkingEvidence_all`](../../ParticleLateLaw.lean) gives $t_N\to\infty$. For $V(t)=$ `evidenceAsymptoticVariance M t`, [`EvidenceLimits`](../../ParticleHorizonInference.lean) gives
$$
 \sqrt N (\mathbb E Y_N-Z)\to0,\qquad
 Nw_N-V(t_N)\to0,\qquad Nw_N/V(t_N)\to1,\qquad
 \sqrt N(Y_N-Z)/\sqrt{V(t_N)}\Rightarrow\mathcal N(0,1).
$$
In fact $V(t)$ has a [strictly positive limit](../../ParticleLateVarianceLimit.lean) $V_\infty=$ `lateVariance M` and $|V(t)-V_\infty|\le C e^{-t}$ for all $t\ge0$. Both $Nw_N$ and the observed $\widehat V_N$ converge to this value, the latter in probability. The unstandardized root-$N$ fluctuation converges to $\mathcal N(0,V_\infty)$. A [fixed outer band](../../ParticleLateVariance.lean) on which the initial response is separated from its mean supplies the lower bound. The exponential error concerns the deterministic variance curve. It gives no population convergence rate for the fit.

[`growingEvidence_all`](../../ParticleLateLaw.lean) gives the same limit at $\lfloor NH_N\rfloor$ for every deterministic real $H_N\to\infty$. For the [infinite deletion sum](../../ParticleLateInfinite.lean) the same finite stopped fit gives standard normal evidence and observed-log pivots, and $\sqrt N(\widehat Z_\infty-Y_N)\to0$ in row $L^2$. In particular $(\widehat V_N/N)/\operatorname{Var}(\widehat Z_\infty)\to1$ in probability. The infinite sum is a limiting statistic. A finite implementation can report $Y_N$.

### Joint late totals

For the original Gaussian walk, [`gaussian_late_joint`](../../ParticleLateJoint.lean) allows each coordinate to use its own fixed bounded Borel mark $f_i$ and either the infinite deletion sum or a measurable index $J_{i,N}$ on the same stream. For each integer $l\ge0$, require $J_{i,N}\ge Nl$ on **every stream** for all sufficiently large $N$. This includes arbitrary deterministic diverging times and the actual shrinking stops by [`gaussian_late_stop`](../../ParticleLateLaw.lean). The indices can inspect the whole stream. The theorem imposes no upper bound on them.

Write $Y_{i,N}$ for these signed totals. With $m_i=\pi f_i$ and $Q(f)$ the limit of the fixed-time total variance along integer horizons, set
$$
 K_{ij}=\tfrac12\big[Q(f_i+f_j)-Q(f_i)-Q(f_j)\big].
$$
Then $\sqrt N(Y_N-m)\Rightarrow\mathcal N(0,K)$, $\sqrt N(\mathbb E Y_N-m)\to0$ and $N\operatorname{Cov}(Y_N)\to K$. [Polarization](../../ParticleLateMatrix.lean) uses the actual row variances of sums, including the dependence between different terminal events. The matrix may be singular. For a deterministic contrast $c$, compute G3 for the single mark $\sum_i c_i f_i$ at **one common late index** on the row. This estimates $c^\top Kc$ in probability. For $c^\top Kc>0$, the estimated variance divided by $N$ is relatively consistent for the actual contrast variance, and the pivot is asymptotically standard normal. [`LateMarkLimits`](../../ParticleLateMark.lean) separates these two conditional fields from the unconditional CLT, scaled moments and absolute consistency. For individual totals use [`growing_mark_all` and `shrinking_mark_all`](../../ParticleLateLaw.lean).

### The physical stopping time

Fix the original Gaussian walk, $N=n+2$, a positive deterministic $\delta_N\to0$ and the first **strict**, uncapped hit $K$. Write $Z$ for evidence, $v_j=e^{-j/N}$, $T_j$ for the completed evidence and $m_K$ for the live likelihood mean **after** replacement $K$. Let $m(t)$ be the conditional mean at mass $e^{-t}$. Centre at the exact positive solution $t_N$ of
$$
 e^{-t_N}m(t_N)=\delta_N\big(Z-e^{-t_N}m(t_N)\big).
$$
The first-order equivalent $-\log(\delta_N Z)$ can introduce a bias on the fluctuation scale.

**One event controls the overshoot.** Put $X_N=(1+\delta_N)v_K m_K/\delta_N$. On every stream, [the previous failed test and the successful test](../../ParticleLateStopBracket.lean) give
$$
 e^{-1/N}T_K\le X_N<T_K,\qquad |X_N-T_K|\le 1/N.
$$
The live mean cannot decrease on deleting a minimum likelihood. This proof keeps every copy and works for any schedule. For the Gaussian walk, [`shrinking_remainder_all`](../../ParticleLateStopRemainder.lean) gives $\sqrt N(X_N-Z)\Rightarrow\mathcal N(0,V_\infty)$, vanishing scaled bias, $N\operatorname{Var}X_N\to V_\infty$ and relative estimation of this variance.

**A correction valid in every dimension.** The crossing equation gives the exact identity
$$
 D_N=t_N-K/N+\log\!\frac{m_K}{m(t_N)}=\log(X_N/Z).
$$
Write $s_K$ for the G3 evidence standard error at the same hit. [`shrinking_time_corrected_all`](../../ParticleLateStopClock.lean) gives $\sqrt N Z D_N\Rightarrow\mathcal N(0,V_\infty)$ and $X_N D_N/s_K\Rightarrow\mathcal N(0,1)$. Here $t_N$ and $m(t_N)$ are population quantities. This is a law for the error about that centre.

**When can the live-mean term be dropped?** For $d<4b$, [the raw time law](../../ParticleLateStopCriterion.lean) and [its pivot](../../ParticleLateStopSharp.lean) give
$$
 \sqrt N(t_N-K/N)\Rightarrow\mathcal N(0,V_\infty/Z^2),
 \qquad T_K(t_N-K/N)/s_K\Rightarrow\mathcal N(0,1).
$$
For the quadratic Gaussian likelihood $b=1$ this includes dimensions two and three. [`shrinking_time_iff` and `shrinking_time_pivot_iff`](../../ParticleLateStopIff.lean) prove that $d<4b$ is necessary and sufficient for these conclusions **for every** shrinking sequence. A counterexample for one sequence suffices for necessity. The actual-variance conclusion above concerns $X_N$. Under [`PriorLogTail`](time-moments.md), [`shrinking_time_moments` and `shrinking_time_corrected_moments`](../../ParticleTimeMoments.lean) give first and second moments and actual variances for the corresponding time errors.

* Put $p=2b/d$. [Peak geometry](../../ParticleLatePeakGeometry.lean) bounds the likelihood deficit by a constant times $a^p$ inside a small strict rank cut of mass $a$, and bounds it below by a positive multiple of $a^p$ outside. [Localized innovations](../../ParticleLateSmallNoise.lean) cost $O(\sqrt{a+1/N})$ on the root-$N$ scale. [Cutoff variation](../../ParticleLateSmallKernel.lean) for a mark supported there costs $C|q-v|(1_{\{\mathrm{mass}<a\}}+a)$ for $a\le q,v\le e^{-1}$. The [all-event estimate](../../ParticleLateCriticalRate.lean) gives the [small-cut rate](../../ParticleLateStopSharp.lean) for each $0\le\gamma<1/2$. Taking $\gamma=\max(0,1-p)$ when $p>1/2$ makes the live-mean correction negligible.
* At $d=4b$, take $\delta_N=e^{-4l}/N$ for a sufficiently large **fixed** integer $l$. A small observed deficit forces half the population into mass $e^{-2l}/N$. [Split the visits](../../ParticleLateEdgeMass.lean) at time $4l$. Early visits are rare and late immigrants have little time to multiply. The [resulting inequality](../../ParticleLateEdge.lean) gives constants $u,\xi>0$ with $\Pr(\sqrt N(t_N-K/N)\le u)\le1/2-\xi$ eventually. This excludes even a degenerate centred Gaussian limit.
* For $d>4b$, [a polynomial tolerance](../../ParticleLateTimeFailure.lean) gives $\sqrt N(t_N-K/N)\to+\infty$ in probability. The deterministic live mean is closer to one than the best likelihood the run has seen.

**Sharp powers and endpoint.** For every real $\beta$, [`shrinking_time_power_iff`](../../ParticleLateStopPower.lean) gives $N^\beta|t_N-K/N|\to0$ in probability for every such sequence exactly when $\beta<\min(1/2,2b/d)$. Put $p_*=\min(1/2,2b/d)$. [`shrinking_time_endpoint_all` and `shrinking_time_endpoint_weighted`](../../ParticleModerateEndpoint.lean) prove tightness for **all** deterministic shrinking tolerances, both at $N^{p_*}$ and on the finer scale
$$
 \sqrt N\,\max(\delta_N,1/N)^{1/2-p_*}\,|t_N-K/N|=O_{\Pr}(1).
$$
For $d>4b$ and $N\delta_N\to\infty$, the error multiplied by $N^{2b/d}$ tends to zero in probability.

**The population mesh.** Suppose $N\delta_N\to\rho>0$ and $d\ge4b$. Set $p=2b/d$, $u=\rho Z$ and let $x_*$ be the minimizer of $V$. For the exact fluid crossing and the first strict hit, [`mesh_time_law`](../../ParticleMeshEndpoint.lean) proves
$$
 N^p(t_N-K/N)\ \Rightarrow\
 c_M\left(A_{p,u}-\frac{u^p}{1+p}\right)+1_{\{d=4b\}}\frac{G}{Z}.
$$
The [Hessian ellipsoid](../../ParticleMeshHitEllipsoid.lean) determines $c_M$. [`mesh_hit_joint`](../../ParticleMeshLaw.lean) gives joint weak convergence of the actual post-replacement average $N^{-1}\sum_i(Nz(X_i(K)))^p$ and $\sqrt N(X_N^*-Z)$ to the independent pair $(A_{p,u},G)$, where $X_N^*=(1+\delta_N)v_K\overline L_K/\delta_N$ and $G\sim\mathcal N(0,V_\infty)$. This pair result allows every fixed $p>0$. [Finite cube integrals](endpoint-plan.md#deterministic-description-of-the-rank-law) characterize $A_{p,u}$. [`mesh_fractions_joint`](../../ParticleMeshFractionLaw.lean) describes the live fractions below finitely many deterministic cuts $a_i/N$, with equality excluded at each cut. [Public examples](CheckExtensions.lean) include `mesh_time_exact` for $\delta_N=\rho/N$. The [rank term has unbounded support](../../ParticleTimeMomentSupport.lean). By the [unrestricted Lean proof](../../ParticleTimeModel.lean), [the scaled variance of $K/N$](time-moments.md#at-the-population-mesh) tends to the strictly positive variance of this time law. At $d=4b$ the [fitted corrected pivot](../../ParticleTimePilotPivot.lean) is asymptotically standard normal. For $d\ge4b$ the [uncorrected time fit](time-fit.md) gives a uniform upper-tail pivot even when the ratios oscillate in a compact positive interval.

The improvement uses [a bound on the sum of proposal changes](../../ParticleModeratePeakKernel.lean) and [the initial prefix estimate](../../ParticleModeratePeakPrefix.lean). For each fixed confidence level the [small-cut bound](../../ParticleModeratePeak.lean) covers every deterministic unit-bounded Borel mark supported in a sufficiently small strict rank cut of mass $a$. The maximum over all event indices of the root-$N$ error in its completed total is $O_{\Pr}(\sqrt a+1/\sqrt N)$. The constants are uniform in the mark. The result does not take a supremum over the entire Borel class inside the probability.

### Nonconstant marks and other schedules

Let $V_H(f)$ be the fixed-time variance of the root-$N$ completed total for a bounded Borel mark. For **any** fixed prior-reversible schedule and $0\le t\le H$, [`scheduledTotalVariance_band`](../../ParticleLatePositiveBound.lean) proves, for $\varepsilon\ge0$,
$$
 2\varepsilon\int_{\{\mathrm{mass}\ge e^{-t}\}}|f-\pi f|\,d\pi
 \le (1+2t)\varepsilon^2+2V_H(f).
$$
A nonconstant mark gives a positive left-hand integral for some finite $t$. Choosing $\varepsilon$ small gives a positive lower bound for all $H\ge t$, uniform in the schedule. A prior-constant mark gives [exactly constant totals](../../ParticleLatePositiveIff.lean) almost surely at all events. Thus whenever the integer-horizon limiting variance exists, it is positive exactly for prior-almost-surely nonconstant marks. Apply this to the **combined** mark for a signed contrast.

[`ScheduleBound`](../../ParticleLateRegular.lean) assumes reversibility and a constant $C>0$ with $|R_q f(x)-R_v f(x)|\le C|q-v|$ for every seed, deterministic Borel $|f|\le1$, $q\ge0$ and $0\le 2v\le e^{-1}$. Here $R$ is the full censored replacement. [`ScheduleBound.late_rate`](../../ParticleLateRate.lean) and [`ScheduleBound.late_joint`](../../ParticleLateScheduled.lean) give the same tail estimate and mixed-index total law as above. [`scheduleBound_of_strips`](../../ParticleLateStrip.lean) suffices if every attempted move is identity or gives every rank strip $[l,u)\subset[0,e^{-1})$ probability at most $D(u-l)$ uniformly in its seed. This covers pure copying, prior redraws and mixtures of such steps in the fixed list. The Gaussian-specific time and family criteria use additional properties of the walk.

### Why there is no tolerance floor for Gaussian totals

Let $v_i=e^{-i/N}$, $w_i=v_i-v_{i+1}$, $q_i$ be the current maximum mass after $i$ replacements and $T_i(f)$ the exact completed total including its live remainder. For all sufficiently large integers $l$, every row, every finite $k\ge Nl$ and every deterministic Borel $|f|\le B$, [`gaussian_late_rate`](../../ParticleLateRate.lean) gives
$$
 \left\|\max_{Nl\le i\le k}\sqrt N\,|T_i(f)-T_{Nl}(f)|\right\|_2
 \le D_B e^{-l/2}.
$$
Only the maximum over events is inside the norm. The estimate uses three steps.

1. **Control an integrated displacement.** For $I_a=1_{\{\mathrm{mass}<a\}}$, [strict rank brackets](../../ParticleLateRank.lean) imply
   $$
    \sum_{i=j}^{k-1}w_i|1_{\{q_i<a\}}-1_{\{v_i<a\}}|
     \le |T_k(I_a)-a|+2/N.
   $$
   This keeps ties at the cutoff. Take a common bound $A$ on $\|T_i(f)-\pi f\|_2$ over deterministic unit marks and events. When $2v_j\le\eta^2$ with $0<\eta\le e^{-1}$, [integrate over $a\le\eta$](../../ParticleLateAreaMoment.lean). If $q_j>\eta$, use $T_k(I_\eta)\le v_{j+1}$ for $k>j$ to pay for the whole remaining mass. The $L^2$ cost of $\sum_{j\le i<k}w_i|q_i-v_i|$ is at most $\eta(2A+2/N)$.
2. **Use the deterministic volume for the prediction.** The [fixed Gaussian walk](../../ParticleLateKernel.lean) changes its expectation by at most $C|q_i-v_i|$ when the cutoff is moved from $v_i$ to $q_i$ late in the run. At $v_i$ the change from the identity is $O(v_i)$ and integrates to zero on the strict cut. [Two deterministic cut tests](../../ParticleLateLive.lean) control the weighted live mean. Add the [martingale maximum](../../ParticleLateNoiseMax.lean) and [exact width correction](../../ParticleLateNoise.lean) to obtain the bound $\eta(10+10C)(1+\sqrt N A)$ for the [root-$N$ variation](../../ParticleLateVariation.lean) from $j$ through $k$.
3. **Absorb the row error.** Choose $\eta$ once so its coefficient is at most $1/2$. A fixed prefix reaches $2v_j\le\eta^2$ for every $N$. [Iterate on each row](../../ParticleLateUniform.lean) starting from $A=2$ to get $A\le K/\sqrt N$. Now use $\eta=2e^{-l/2}$ to obtain the stated decay. [Truncation on the same row](../../ParticleLateIndex.lean) allows unbounded indices and infinite sums. [Fixed-time approximation](../../ParticleLateTransferCLT.lean) passes the first two moments and characteristic functions to the limit. The [G3 tail estimate](inference.md#inference-and-cost) handles the fit separately.

The earlier [compact-window argument](../../ParticleHorizonLaw.lean) also covers times that remain in bounded positive intervals. The argument above uses discounting and the uniform cutoff variation bound, available for the fixed Gaussian proposal and the [other schedules described above](#nonconstant-marks-and-other-schedules). The growth range for full paths and the physical log clock is separate.

### Gaussian approximation on growing intervals

**Scheduled paths.** Fix a finite list of `PathTest` coordinates and a cap $H(j)>j$ for each integer $j\ge0$. [`growingPathCLT`](../../ParticleHorizonPathLaw.lean) chooses continuous Gaussian laws $Q_j$ on $[0,j]$ with the scheduled covariance, and one nondecreasing $b_N\to\infty$. Eventually, simultaneously for every $j\le b_N$, each [error](../../ParticleHorizonPath.lean) is less than $1/(b_N+1)$.

* The polygon law is compared with $Q_j$ in Lévy–Prokhorov distance for the uniform norm on that interval. The row $L^2$ norm of the raw-to-polygon uniform error has the same bound.
* The mean error and the actual two-time covariance error of the root-$N$ coordinates are uniform in the observation times and coordinates. Raw supremum moments are compared for all positive integer orders through $b_N$.

This includes ordinary records, moving cuts, capped strict reports and completed signed totals. [`growingPath_distance`](../../ParticleHorizonPathLaw.lean) permits any deterministic integer sequence eventually inside the window. The comparison is on each common finite domain. The window can depend on the list, caps, model and schedule.

**Raw path events on real intervals.** [`growingRawCLT`](../../ParticleHorizonRaw.lean) gives a family $Q_B$ for all real $B\ge0$. [Restricting $Q_D$ to $[0,B]$](../../ParticleHorizonRestrict.lean) gives exactly $Q_B$ whenever $B\le D$, even across different search caps. Choose any enclosing integer sequence $J_N\le b_N$ eventually, for instance $J_N=b_N$. Fix $\varepsilon>0$. Eventually, for every $0\le B\le J_N$ and every set $A$ of vector paths on $[0,B]$, the raw fluctuation $W_N$ with cap $H(J_N)$ satisfies
$$
 \Pr^*(W_N|_{[0,B]}\in A)\le Q_B^*(A^{\varepsilon})+\varepsilon,
 \qquad
 Q_B^*(A)\le \Pr_*(W_N|_{[0,B]}\in A^{\varepsilon})+\varepsilon .
$$
Here $A^{\varepsilon}$ contains paths within uniform distance strictly less than $\varepsilon$ of some path in $A$. A superscript star denotes outer probability. For $Q_B^*(A)$ take the continuous paths whose underlying functions belong to $A$. The subscript star denotes inner probability. The second bound exhibits a measurable subset of the raw neighbourhood event. The [comparison](../../ParticleHorizonEvents.lean) uses an open set of continuous paths and the probability of a large interpolation error. Only the long polygon is restricted. The shorter polygon can have a different final knot, and the raw reports keep the enclosing cap throughout. The comparison requires no measurability of the raw process as a map into the uniform topology.

**Physical clock.** For the current maximum mass $q_k$ after event $k$, [`growing_clock`](../../ParticleHorizonClock.lean) allows every deterministic real $u_N$ eventually in a common interval $[1,b_N]$ with $b_N\to\infty$. The fluctuation $\sqrt N(-\log q_{\lfloor Nu_N\rfloor}-u_N)$ is asymptotically standard normal after division by the square root of either `cutVariance S (u N)` or the observed `clockFit`. [`ClockLimits`](../../ParticleHorizonClockLaw.lean) includes scaled bias, absolute and relative variance errors and the fitted-to-actual variance ratio. The speed of this interval is also unspecified.

### A necessary horizon restriction

For the original Gaussian walk, suppose the list includes the moving unit cut `.record (.unitCut d)`. Even if the comparison law and enclosing cap can vary, [`gaussian_horizon_necessary`](../../ParticleLateHorizonSupport.lean) shows that comparison with the scheduled Gaussian law at every fixed positive slack eventually requires
$$
 N e^{-H_N}\to\infty .
$$
The actual unit record is nonnegative, so its centred root-$N$ version is bounded below by $-\sqrt N$. The [rare-clock variance growth](../../ParticleLateHorizonSupport.lean) forces a nonvanishing Gaussian lower tail beyond that bound on any subsequence with bounded $Ne^{-H_N}$. If $H_N-\log N\to\infty$, the [physical log clock lags by a diverging amount](../../ParticleLateHorizonVisit.lean) in probability and [even fixed slack $1/4$ fails](../../ParticleLateHorizon.lean) for the unit cut. An explicit sufficient window for the full comparison remains open.

### Explicit horizon bounds

Set $a=4\cdot 2^T+7$ and $\alpha=1/(2a)$. For every fixed integer $p\ge1$ and every deterministic Borel mark $|f|\le B$, the $L^p$ norm of the supremum error on $[0,H]$ is at most $C_{p,B} e^{aH}/\sqrt N$ for the [interpolated record](../../ParticleHorizonRecord.lean) and the [completed live mean](../../ParticleHorizonRange.lean). The constant may depend on the fixed model and schedule. It is uniform in $H\ge0$, $N$ and the choice of mark, which can change between rows. In particular [`record_log_lp`](../../ParticleHorizonRangeRecord.lean) allows $H=c\log N$ for $0\le c<\alpha$.

For every $H\ge0$ and $\varepsilon>0$, [`relative_cutoff_bound`](../../ParticleHorizonCut.lean) bounds the probability that the relative current mass or the log clock incurs an absolute error of at least $\varepsilon$ anywhere in $[0,H]$ by $(C_p e^{aH}/(\sqrt N\min(\varepsilon,1)))^p$. Thus `relative_cutoff_log` gives uniform consistency in probability over the same logarithmic interval.

The [strict rank comparison](../../ParticleHorizonRecordRank.lean) bounds $\sqrt N\min(e^t|q_{\lfloor Nt\rfloor}-e^{-t}|,1)$ by twice the largest absolute centred unit cut. In the [prediction step](../../ParticleHorizonRecordDrift.lean) the bounded drift controls large displacements. The recursion coefficient is five at every time. The [source exponent](../../ParticleHorizonSource.lean) is $4\cdot2^T+1$. The factorial series costs $e^{5H}$ and one further exponential absorbs polynomial factors. The historical atom bound counts the whole tied shell, and the last partial birth remains in the record.

For each fixed accuracy $\varepsilon>0$ and mark envelope $B$, some $\eta>0$ works for all positive integers $p$. For each $p$, take $N$ sufficiently large depending on $p$. For any $0<\delta<\eta$, the outer probability of an error at least $\varepsilon$ at **any** $0\le t\le K(\rho)/N$ for **any** $\delta\le\rho<\eta$ is at most
$$
 C_{p,\varepsilon,B}\left(\delta^{-a}/\sqrt N\right)^p .
$$
Use [`stopped_live_uniform_bound`](../../ParticleHorizonRangeStop.lean) for a bounded mark and [`stopped_cutoff_uniform_bound`](../../ParticleHorizonCutStop.lean) for the relative current mass and current log clock. This proves consistency through the stop for $\delta_N\to0$ with $\delta_N\ge N^{-c}$ eventually, $0<c<\alpha$.

For the completed signed total $Y_k(f)$, [discount the prefix suprema through $j+1$ by $e^{-j}$](../../ParticleHorizonTotalStep.lean) to bound the root-$N$ supremum through integer time $m$ by [a constant times $e^{(a-1)m}$](../../ParticleHorizonTotalMoment.lean) in $L^p$. Balance with $2B e^{-m}$ on the original scale at $m=\lfloor\alpha\log N\rfloor$. [`allTotal_rate`](../../ParticleHorizonTotalRate.lean) gives
$$
 \left\|\sup_{k\ge0}\left|Y_k(f)-\pi(f)\right|\right\|_p\le C_{p,B} N^{-\alpha}.
$$
This covers [measurable indices, positive data-dependent tolerances and the infinite deletion sum](../../ParticleHorizonTotal.lean). The studentized smooth-evidence law above assumes deterministic tolerances.

### Marks constant near the peak

Suppose $f$ is bounded Borel and equals a constant on $\{x:\operatorname{mass}(x)<e^{-b}\}$ for some fixed $b\ge0$. Once the maximum live mass falls **strictly** below $e^{-b}$, the [completed total](../../ParticleHorizonTail.lean) and [each G3 total score](../../ParticleHorizonTailG3.lean) stay constant. The [centred historical record](../../ParticleHorizonFrozen.lean) also stays constant once both strict clearance and $t\ge b$ hold, since the fluid centre then has the same slope as the observed record. At any fixed $H>b$ the probability of failing to clear by $\lfloor NH\rfloor$ decays faster than any fixed inverse power.

* [`horizonRecordCLT` and `stoppedRecordCLT`](../../ParticleHorizonFrozenCLT.lean) give joint weak convergence at any $H_N\to\infty$ or first likelihood stop for any positive $\delta_N\to0$. The stopped record uses its fluid centre at the realized $K/N$.
* [`lateTotalJointCLT`](../../ParticleHorizonTailCLT.lean) allows a finite list mixing growing horizons, shrinking stops and infinite signed sums. It includes mixed moments, scaled bias and actual scaled covariance. Use the fixed comparison covariance at $H>b$.
* [`lateTotal_standardNormal`](../../ParticleHorizonTailPivot.lean) uses positive limiting variance and a fit at late event indices. For the original Gaussian sampler [`gaussian_stopped_mark`](../../ParticleHorizonTailGaussian.lean) needs only prior nonconstancy in addition to the mark assumptions. A concrete example is the fixed strict rank indicator with $b>0$ and prior mean $e^{-b}$.

The ordinary smooth likelihood varies all the way to the peak. For this mark the [pathwise tail bound](../../ParticleHorizonTail.lean) is $v_j(1-\mathrm{likelihoodMass}(q_j))$. Thus [`infiniteTotal_evidence_root_lp`](../../ParticleHorizonTailMoment.lean) proves $\sqrt N(\widehat Z_\infty-\widehat Z_K)\to0$ in every positive integer $L^p$ when $\sqrt N\delta_N$ stays bounded. For the original Gaussian walk [`infinite_evidence_all`](../../ParticleLateInfinite.lean) now gives $L^2$ equivalence and studentization at every shrinking rate.

[Public examples](CheckExtensions.lean) · [Proof record](next-session.md#growing-horizons-and-shrinking-tolerance-studentization)

## Largest initial family through the stop

**Which family?** At initialization label each slot by its own index. At every birth assign the newborn the family of the chosen survivor, including when a proposal moves to a new site. Let $F_a(j)$ count current descendants of founder $a$ after $j$ replacements and $R_a(j)$ count that founder and all its births through $j$, including deleted descendants. A region, a physical site and an initial family can have different occupancies.

For any fixed schedule, even without reversibility, [`family_exponential_bound`](../../ParticleShrinkingFamily.lean) gives, for every event count $k$ and integer $q\ge1$,
$$
 \Pr\!\left(\exists j\le k,\exists a:\ R_a(j)\ge 2q e^{k/(N-1)}\right)\le N2^{-q}.
$$
[The conditional increment](../../ParticleFamilyMoments.lean) is the surviving family fraction. This is at most $R_a(j)/(N-1)$ at event $j+1$. For $x=R_a(j)$ the [rising factorial](../../ParticleShrinkingFamilyMoment.lean) satisfies $x((x+1)^{\overline q}-x^{\overline q})=q x^{\overline q}$. Hence $\mathbb E[R_a(k)^q]\le q!(1+q/(N-1))^k$. Use [the sum over founders](../../ParticleShrinkingFamilyTail.lean) at the last event since $F_a(j)\le R_a(j)\le R_a(k)$. This argument also gives [every polynomial probability bound](../../ParticleShrinkingFamilyNumeric.lean) for reaching a fixed fraction of $N$ by time $c\log N$, $0\le c<1$.

**At the first strict smooth likelihood stop.** Assume a fixed prior-reversible schedule. For each positive integer $p$, [`stopped_family_rate`](../../ParticleShrinkingFamilyScale.lean) gives constants $A,\eta>0$ and $C\ge0$ such that for all sufficiently large $N$ and each $1/N\le\delta<\eta$,
$$
 \Pr\!\left(\exists j\le K(\delta),\exists a:\ R_a(j)\ge A(\log N)/\delta\right)
 \le C N^{-p/2}.
$$
Take [a logarithmic moment order](../../ParticleShrinkingFamilyPower.lean) and bound $K/N$ by $1+|\log Z|-\log\delta$ using the clock estimate. [The factor $N/(N-1)$](../../ParticleShrinkingFamilyHorizon.lean) is retained in the exponent. The family estimates are upper bounds on outer probability. Constants work across tolerances, with one deterministic tolerance inside the probability.

In particular, if $\delta_N>0$, $\delta_N\to0$ and $N\delta_N/\log N\to\infty$, [`stopped_family_sublinear`](../../ParticleShrinkingFamilyScale.lean) bounds the probability that any founder ever reaches a fixed positive fraction of the live population through the stop by $O(N^{-p/2})$ for every fixed positive integer $p$. This does not identify a transition scale for coalescence or imply survival of a mode.

### The sharp Gaussian family criterion

For the original Gaussian walk define $F_N^*=\max_{0\le j\le K}\max_i F_i(j)/N$. With any positive deterministic $\delta_N\to0$, [`gaussian_stopped_family_iff`](../../ParticleLateFounderIff.lean) proves
$$
 F_N^*\xrightarrow{\mathbb P}0\quad\Longleftrightarrow\quad N\delta_N\to\infty.
$$
For all sufficiently large rows, $1\le N\delta$, sufficiently small $\delta>0$ and $\varepsilon>0$, the [finite-row bound](../../ParticleLateFamily.lean) is $C(1+\varepsilon^{-2})/(N\delta)$. Conversely, for any $D<\infty$ and $\eta>0$ there is $\varepsilon>0$ such that $\Pr(F_N^*\ge\varepsilon)\ge1-\eta$ eventually on rows with $N\delta_N\le D$. This maximum is over the whole stopped history. It does not identify the founder present at the hit or the time of a common ancestor.

1. [Control the maximum rank](../../ParticleLateCutoffUpper.lean). For $k\le2N\log N$ and $v_k\le ca$, the probability that $q_k\ge a$ is at most $C/(Na)$. The [rank total](../../ParticleLateCutoffLower.lean) loses at most a fraction $Cq_i/N$ per event after compensating for initial error, innovation and event widths. Bound [the cumulative loss](../../ParticleLateCutoffSum.lean) and use the [small-cut second moment](../../ParticleLateCutoffNoise.lean).
2. [Restrict the family count](../../ParticleLateFamilyInner.lean) to records of mass below $a$. For one founder with restricted count $X$ and historical count $Y$, control $X(X+1)+aY(Y+1)+2DaY$. Its initial expectation is $(4+2D)a$ and the growth exponent is at most $(2+D\sqrt a)/(N-1)$ per birth. [Sum over time blocks](../../ParticleLateFamilyHorizon.lean) with decreasing cut masses. Up to $H\le2\log N$ the resulting bound for reaching live fraction $\varepsilon$ is $C(1+\varepsilon^{-2})e^H/N$.
3. For necessity use time $\log N-b$ with a sufficiently large constant $b$. With high probability it precedes the stop on the specified rows and all live labels then lie inside mass $A/N$ for some fixed $A$. At fixed earlier time $J$ only a [bounded number of records](../../ParticleLateFamilyEarly.lean) have entered that cut with high probability. The [expected contribution of the other founders](../../ParticleLateFamilyImmigrant.lean) in units of $N$ is $O(Ae^{-J})$. Choose $J$ after $A$. [One early founder](../../ParticleLateFounderCover.lean) must then account for a positive fraction of the live cloud.

### Visiting a shrinking peak region

Let $a_N>0$ and let a visit mean any live mass strictly below $a_N$ at any event from initialization through the first strict hit. On the original Gaussian walk, [`gaussian_rare_hit_iff`](../../ParticleLateRareIff.lean) gives
$$
 \Pr(\text{no visit})\to0\quad\Longleftrightarrow\quad
 N a_N\log(1/\delta_N)\to\infty.
$$
The strict rank cut remains occupied once entered. [`gaussian_rare_present_iff`](../../ParticleLateRareIff.lean) therefore gives the same criterion for a live representative at the hit. The miss probability is at most $C_p N^{-p/2}+\exp(-cNa_N\log(1/\delta_N))$ for every positive integer $p$ and sufficiently small tolerance. Once the maximum mass drops below $e^{-1}$, all surviving seeds lie in a compact region. The [Gaussian density and Metropolis acceptance](../../ParticleLateRareMinor.lean) give a chance at least $ca_N$ per birth until the first entrance. Conversely, [before a visit](../../ParticleLateRareSurvival.lean) every entering child needs an accepted proposal, with probability at most $Ca_N$. This gives a positive lower bound on the miss probability when the product stays bounded.

**Occupancy is a different event.** For $0<\varepsilon_N\le1$, [`gaussian_rare_stopped` and `gaussian_rare_live`](../../ParticleLateRareStop.lean) bound both historical and live counts in the cut through $K$. The probability of reaching $N\varepsilon_N$ tends to zero if
$$
 N a_N\left(1+\max\left(0,\log\frac1{N\delta_N\varepsilon_N}\right)\right)\to0.
$$
For example, take $\delta_N=1/N$ and $a_N=1/(N\sqrt{\log N})$. A visit is then likely, while no fixed positive fraction of the population is likely to occupy the cut. Both results concern strict rank cuts. For moving subsets, see [the inner and outer criteria](#moving-borel-subsets-at-the-stop).

### Moderate deviation bounds

**The strict count.** Fix $b>0$ and let $q_j$ be the largest prior mass coordinate of the $N=n+2$ live labels after $j$ replacements. Start at $j=0$. Put
$$
 J_N=\inf\{j:q_j<e^{-b}\},\qquad g_b(x)=1_{\{\mathrm{mass}(x)<e^{-b}\}},
 \qquad V_b=\operatorname{Var}(\Xi_b(g_b)).
$$
For the original fixed-attempt Gaussian walk, [`firstStrictCount_mdp M hh hb`](../../ParticleModerateLaw.lean) proves the [fixed-level conjecture](../../PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#tail-probabilities-beyond-the-central-limit-theorem). Use `hh : ParticleReview.Moderate.Scale h` for $h_N\to\infty$ and $h_N/\sqrt N\to0$. For example, `Scale.power` allows $h_N=N^\alpha$ for any $0<\alpha<1/2$. The normalized count
$$
 Y_N=\frac{J_N-Nb}{\sqrt N\,h_N}
$$
satisfies a moderate-deviation principle of speed $h_N^2$ and rate $I_b(x)=x^2/(2V_b)$. [The variance is positive](../../ParticleModerateHit.lean) and includes the initial cloud. It is the same variance as in the clock CLT because the count fluctuation is equivalent to the **negative** strict record.

* The [`MDP` structure](../../ParticleModerateRate.lean) takes $X_N=(J_N-Nb)/\sqrt N$. [`MDP.upper_set`](../../ParticleModerateHitRate.lean) gives $\Pr(Y_N\in E)\le e^{-s h_N^2}$ eventually for $s<R$ whenever $I_b\ge R$ throughout $E$. [`MDP.lower_set`](../../ParticleModerateHitRate.lean) gives $\Pr(Y_N\in E)\ge e^{-s h_N^2}$ eventually for any $x$ in the interior of $E$ and $s>I_b(x)$. For arbitrary sets the statements use outer probability.
* For $x>0$, the probabilities of $Y_N\ge x$ and $Y_N\le-x$ are eventually positive. [Their logarithms divided by $h_N^2$](../../ParticleModerateHitLog.lean) tend to $-I_b(x)$, also for strict tails and for $|Y_N|\ge x$. These are logarithmic asymptotics. They give no prefactor.
* [`gaussian_currentMass_tendsto_zero`](../../ParticleModerateClear.lean) proves $q_j\to0$ almost surely as $j\to\infty$ on **each fixed row**. Thus [the zero convention on a miss](../../ParticleModerateHitCount.lean) affects a null event. In [the proof](../../ParticleModerateClearBound.lean), each $0<a<u<1$ gives a uniform-in-$k$ bound $N/(c_u a)$ on $\sum_{j<k}\Pr(a\le q_j<u)$. The constant can deteriorate as $u\uparrow1$. No unconditional time moments follow here.
* [`cappedCount_mdp`](../../ParticleModerateLaw.lean) also works for fixed $H>b$. Reaching the last grid point costs less than $e^{-Lh_N^2}$ eventually for every $L>0$, including first clearance exactly there. [`record_mdp`](../../ParticleModerateLaw.lean) covers fixed bounded Borel records at deterministic times of positive limiting variance. [Zero variance](../../ParticleModerateZero.lean) is equivalent to negligible absolute tails at every positive threshold on the moderate scale.

**Why the stronger estimate holds.** At fixed $H$, [large founding families](../../ParticleLateModerate.lean) and [shell errors from ties](../../ParticleLateModerateShell.lean) have super-exponentially small probabilities. The [bracket estimate](../../ParticleModerateBracket.lean) gives $e^{-cN}$ at each fixed accuracy. [Exponential tilting](../../ParticleModerateBackward.lean) accounts for the initial cloud and every completed birth at its right endpoint. [The drift comparison](../../ParticleModerateDrift.lean) holds even after conditioning on an event of probability at least $e^{-Lh_N^2}$. For [strict inversion](../../ParticleModerateHitTransfer.lean), a deterministic right window of length $A h_N/\sqrt N$ controls the change in the centered record and catches the hit. All results retain the original sampler and ties. The level and test are fixed across rows. [Proof details](../../ParticleModerateLaw.lean) · [Lean calls](CheckExtensions.lean)

### Moving Borel subsets at the stop

**At and below the mesh.** Let $N\delta_N$ be eventually bounded, $L_N=\log(1/\delta_N)$ and $R_N=1+\max(0,L_N-\log N)$. [The maximum live rank](../../ParticleOccupancyCutoff.lean) at the strict stop is of order $1/(NR_N)$ in probability, with both tails controlled. Take any deterministic Borel set $D_N$. Split the strict cut of rank $a/(NR_N)$ into $A$ inside $D_N$ and $B$ outside. By [`gaussian_occupancy_iff`](../../ParticleOccupancyLaw.lean), presence at the stop has probability tending to one exactly when $NR_N\pi(B)\exp(-NL_N\pi(A))\to0$ at every fixed $a>0$. For $N\delta_N\to\rho>0$ test $NL_N\pi(D_N\cap\{z<a/N\})\to\infty$ for every $a>0$. For $L_N/R_N$ bounded test $NR_N\pi(B)\to0$. [Proof](occupancy-review.md) · [Public examples](CheckExtensions.lean)

**First entry below the mesh.** For $N\delta_N\to0$ the [scaled maximum](../../ParticleFineCutoff.lean) $NR_Nq_K$ converges to an exponential variable $E$ of rate $Tg_\Sigma(0)/p_\pi(x_*)$ independently of the corrected evidence Gaussian $G$. For $p=2b/d$ and $\sqrt N/(NR_N)^p\to j<\infty$, the [time limit](../../ParticleFineLaw.lean) is $jc_M E^p+G/Z$. The corresponding G3 statistic has limit $(Zjc_M E^p+G)/\sqrt{V_\infty}$. If the ratio diverges, scaling the time advance by $(NR_N)^p$ gives $c_M E^p$. [Proof and quantifiers](occupancy-review.md#the-finer-law-below-the-mesh)

**Time below the mesh.** At $N\delta_N\to0$ use the exact fluid crossing $t_N$. [`submesh_time_iff` and `submesh_time_pivot_iff`](../../ParticleOccupancyStopTimeLaw.lean) characterize the centered Gaussian limit of $\sqrt N(t_N-K/N)$ and the standard normal G3 time pivot by $\sqrt N/(NR_N)^{2b/d}\to0$. This includes every such tolerance when $d\le4b$. [Proof](occupancy-review.md#time-below-the-mesh)

**Above the mesh.**

Take the original Gaussian walk, deterministic $\delta_N>0$ tending to zero and $N\delta_N\to\infty$. Write $K$ for the strict evidence stop and $Z$ for the evidence. [`gaussian_stop_cutoff_relative`](../../ParticleModerateCutoff.lean) gives $q_K/\delta_N\to Z$ in probability for the actual maximum live mass. The proof compares the completed strict rank totals at $K$ and $K+1$ with the assigned weight $v_K$. It uses the [sharp estimate for small cuts](../../ParticleModeratePeak.lean).

Let $A_N$ be any deterministic Borel subset. Presence means that at least one live label belongs to it **after replacement at $K$**. If eventually $A_N\subset\{\mathrm{mass}<c\delta_N\}$ for some fixed $c<Z$, then [`gaussian_mode_iff`](../../ParticleModerateMode.lean) gives
$$
  \Pr(\text{presence at }K)\longrightarrow 1
  \quad\Longleftrightarrow\quad
  N\pi(A_N)\log(1/\delta_N)\longrightarrow\infty .
$$
No positive lower bound on its angular share is needed. The [entrance bound](../../ParticleModerateModeEntry.lean) uses a compact lower bound on the Gaussian proposal. While $q_j\ge c\delta_N$, no label in the set can be deleted. For the converse, [`gaussian_mode_miss_lower`](../../ParticleModerateModeMiss.lean) needs only $\delta_N\to0$ through positive values and eventual containment in $\{\mathrm{mass}<e^{-1}\}$. For each fixed $B$ there is an $\varepsilon>0$ such that on every sufficiently large row with $N\pi(A_N)\log(1/\delta_N)\le B$, the probability of missing $A_N$ from initialization through $K$ is at least $\varepsilon$. This applies even when the bound holds only along a subsequence.

For an arbitrary $A_N$ write $A_N(c)=A_N\cap\{\mathrm{mass}<c\delta_N\}$. The divergence condition for $A_N(c)$ at **one** $c<Z$ suffices. Presence with probability tending to one requires it at **every** $c>Z$. [`gaussian_mode_outside`](../../ParticleModerateModeWindow.lean) gives vanishing presence if the entire set lies at mass at least $c\delta_N$ for a fixed $c>Z$. Sets concentrated in a shrinking band about $Z\delta_N$ can fall between these criteria. The earlier sharp strict-cut theorem still allows arbitrary shrinking rates.

**At the exact fluid rank.** Write $r_N=e^{-t_N}$, $s_N=\sqrt{r_N/N}$ and $B_N(D)=N\pi(D)\log(1/\delta_N)$. The [centered maximum](../../ParticleBandFluctuation.lean) divided by $s_N$ converges to a centered Gaussian of variance `rareCoefficient M x` in $(0,2)$. [Centering at $Z\delta_N$ can fail](../../ParticleBandShiftLaw.lean). For $w_N\to\infty$ and $w_Ns_N/r_N\to0$ put $D_\pm=D\cap\{z<r_N\pm w_Ns_N\}$. With $\lambda=Tg_\Sigma(0)/p_\pi(x_*)$, [`gaussian_band_miss`](../../ParticleBandLaw.lean) gives
$$
e^{-\lambda B_N(D_+)}-o(1)
\le \Pr(\text{live absence of }D\text{ at }K)
\le e^{-\lambda B_N(D_-)}+o(1)
$$
uniformly over deterministic Borel $D$. If $B_N(D_+)-B_N(D_-)\to0$, [likely presence](../../ParticleBandClear.lean) is equivalent to $B_N(D\cap\{z<r_N\})\to\infty$. [Historical avoidance](../../ParticleBandAvoid.lean) uses the whole budget for targets strictly inside $2r_N$. [The strip example](../../ParticleBandExample.lean) separates these events. The [thin strip limit](band-review.md#thin-strips) resolves strips starting at $r_N+D s_N$ with a fixed positive entrance budget.

The [joint band limit](band-review.md#one-gaussian-draw-for-the-whole-band) couples the observed maximum with the strict-total deficits at any finite list of deterministic levels asymptotic to $r_N$. For these scaled variables [every second moment and cross moment](band-review.md#actual-second-moments-at-the-strict-hit) tends to the E2 coefficient. For all $D$ in a fixed bounded interval the live fraction at or above $q_K+D s_N$, multiplied by $\sqrt{Nr_N}$, differs from $(-D)_+$ by an error tending uniformly to zero in outer probability. [At $D=0$](../../ParticleBandProfile.lean) this controls every label tied at the maximum.
