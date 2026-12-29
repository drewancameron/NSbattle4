# A shorter route to completed totals with bounded Borel marks

[Research map](README.md) · [Ancestor covariance proposal](inference.md) · [Target spaces](boundaries.md)

**T1 is proved.** [The comparison](../../ParticleTotal.lean) for exact completed signed totals uses the integrated live error. [The joint law](../../ParticleJointLaw.lean) allows bounded Borel marks, includes both endpoints and gives all fixed mixed moments jointly with records and strict threshold reports. [T2](#t2-paths-native-covariance-and-stopping) extends this to paths, native covariance and stopped totals.

[Salomone et al., Algorithms 2–3 and Propositions 1–2](https://doi.org/10.1093/jrsssb/qkaf015) treat evidence in a population SMC construction. [Walter, §2](https://arxiv.org/pdf/1412.6368) integrates ideal survival estimates with geometric weights. The estimand here is the actual completed exponential-width total, on rows with one updated slot. The proof starts from NSbattle3 G5.56 and G5.61, checked against the final reading and [compiled Gaussian marked response](../../MarkedResponse.lean).

## T1. A finite-dimensional contract

For each `M : Model d`, `S : RefreshSchedule M`, `hrev : S.Reversible`, finite $H\ge0$ and finite list of pairs $(t_i,g_i)$, $0\le t_i\le H$, $g_i$ bounded Borel with individual envelopes, set $N=n+2$, $k=\lfloor Nt\rfloor$ and $v_j=\exp(-j/N)$. On `runLaw M.toSamplerData n` define
$$
 Z_k(g)=\sum_{j=1}^k(v_{j-1}-v_j)g(Y_j^-)+v_k L_k^N(g),\qquad
 B_sg=C_s(P_sg-g).
$$
$Y_j^-$ is the deletion at event $j$ and $L_k^N$ is the live mean **after** replacement. $C_s$ cuts at $z<r_s=e^{-s}$ and $P_s$ uses the full ordered product at $r_s$. The desired centred Gaussian covariance is
$$
 \operatorname{Cov}_{\pi}(w_0^{t,g},w_0^{u,h})
 +\int_0^{t\wedge u}\operatorname{Cov}_{\mu_s}(w_s^{t,g},w_s^{u,h})\,ds,\quad
 w_s^{t,g}=r_s g+\int_s^t r_v U_{s,v}B_v g\,dv\quad(0\le s\le t).
$$
For `UniformTimeTest H` extend the curve **constantly** after $t$. Use [`S.generalDrivingNoise`](../../RefreshDrivingVector.lean) with initial test $w_0$ and birth curve $s\mapsto w_s$. Lean proves rowwise square integrability and
$$
 \left\|\sqrt N[Z_{\lfloor Nt\rfloor}(g)-\pi g]
   -\mathrm{generalDrivingNoise}_S(t,w_0,w_\cdot,n)\right\|_{L^2}\to0.
$$
Then [`S.generalDrivingNoise_vector_clt`](../../RefreshDrivingCLT.lean) supplies weak convergence under the original laws. Combine it in the same call with the backward tests for any fixed records or deterministic cut evaluations, including those used in [A1](thresholds.md). For second moments use the driving bracket in $L^1$ plus the approximation. For higher moments use the [completed-total supremum bounds](../../ParticleTotalMoments.lean) and [uniform integrability of monomials](../../ParticleMixed.lean).

## How to get the comparison

**Exact discrete identity.** Use `S.liveSum_succ_sub` from [the record module](../../RefreshRecords.lean) and set $B_j^+$ to the newborn. Direct subtraction gives
$$
 Z_j(g)-Z_{j-1}(g)=\frac{v_j}{N}\{g(B_j^+)-L_{j-1}^N(g)\}
 +\frac{(N-1)(v_{j-1}-v_j)-v_j}{N}
       \{g(Y_j^-)-m_j^-(g)\}
 +\frac{v_j}{N}\{L_{j-1}^N(g)-m_j^-(g)\},
$$
where $m_j^-$ is the mean over the $N-1$ survivors before the birth. The last two summands together are $O(\|g\|_\infty/N^2)$ per event. An equivalent remainder is $(v_{j-1}-v_j-v_j/N)(g(Y_j^-)-L_{j-1}^N(g))$. No independence is used.

**Conditional mean.** Split the first term at the predicted birth mean, given the first $j-1$ events and order $j$. For $s$ in the open cell with $\lfloor Ns\rfloor=j-1$, subtract the centred live fluctuation from [`S.recordPredictiveDrift`](../../RefreshPredictionDrift.lean). The identical fluid centres cancel. The result equals
$$
 \Xi_s^N(B_sg)+\mathrm{driftResidualIntegrand}_s(g)
                        -\mathrm{liveTrimResidual}_s(g).
$$
Indeed both the generator and the trimmed live test subtract the same shell trace for $0<s<H$. At a terminal grid point the predictive drift has a separate zero convention. This endpoint has zero integration weight. Keep the physical Borel representative. Integrating in $s$ is legitimate even if a mark jumps on dense sets of levels.

**Exact integration over completed cells.** The [Lean recursion](../../ParticleTotalStep.lean) separates the innovation at $j/N$ from the difference between the conditional birth mean and the previous live mean. Integrate the latter step function against $r_s$ over each cell. The [width and partial-cell error](../../ParticleTotalApproximation.lean) after scaling is at most $4\|g\|_\infty/\sqrt N$. [The residual comparison](../../ParticleTotalPhysical.lean) integrates row norms directly using $r_s\le1$. It needs only almost-everywhere fixed-time limits for the two local errors. The resulting approximation is
$$
 I_N(g)+N^{-1/2}\sum_{j\le Nt}v_j\epsilon_j(g)
       +\int_0^t r_s\Xi_s^N(B_sg)\,ds ,
$$
where $I_N$ is the centred root-scaled initial mean and $\epsilon_j=$ `S.birthInnovation n (j-1)`.

**Replace the record inside the integral.** For every deterministic $s$, $B_s g$ is one bounded Borel test. Apply [`S.recordComparisonError_tendsto_of_borel`](../../RefreshComparison.lean) at that time. The [integrated comparison](../../ParticleTotalIntegral.lean) uses its uniform norm bound, parameter measurability, Minkowski and dominated convergence on the integral of row norms. There is no supremum over all Borel functions inside the probability. No estimate uniform over the exceptional sets of individual marks is needed.

**Interchange.** In `S.backwardNoise` the innovation at event $j$ occurs exactly for $s\ge j/N$. Exchange the finite sum and the integral, pull conditional kernel integrals through bounded Fubini, and combine $v_j g$ with the interval from $j/N$ to $t$. The resulting test for that innovation is precisely $w_{j/N}^{t,g}$. The initial integral starts at zero. Verify `UniformTimeTest` by the supported first-time equation in [E1](efficiency.md), or the existing [backward-time estimates](../../RefreshBackwardTime.lean) and the length of the changed integration interval. The time modulus is spatially uniform for the response even though $s\mapsto B_s g$ need not be continuous in supremum norm.

## T2. Paths, native covariance and stopping

**Closed time interval.** [`totalPathCLT S F hrev hH hf bf`](../../ParticleTotalPath.lean) takes any finite family of bounded Borel marks, including repetitions, on $[0,H]$ with $H\ge0$. One continuous centred Gaussian law gives vector $J_1$ convergence of the raw paths and uniform weak convergence of their mesh-$1/N$ polygons, with all mixed evaluation and supremum moments. [`total_bias_covariance`](../../ParticlePathScale.lean) covers both original scales uniformly in both times. The [examples](CheckExtensions.lean) check the repeated unit mark, whose exact total is one and whose covariance vanishes. At $H=0$ every total is its initial empirical mean.

[The modulus proof](../../ParticleTotalModulus.lean) uses the physical G5.55 identity. Its terms are a fixed historical record, an integral with a random Lipschitz bound from the live supremum moments, and a mesh error bounded by $3\|g\|_\infty/\sqrt N$. This avoids a separate tightness argument for each backward response. For mixed lists use [`jointPathCLT`](../../ParticleJointPath.lean) on $[0,B]$ with a cap $H>B$ for the thresholds. The same joint law includes every cross-covariance.

**Native covariance.** For an existing rank presentation `P`, [`targetTotalCov`](../../ParticleTargetEvidence.lean) uses only target quantities. [Each ordered step](../../ParticleTargetKernel.lean) intertwines through `P.mass_encode` and `P.realizes_kernel_map`. The [supported response](../../ParticleTargetResponse.lean) then intertwines term by term, giving [`nativeJointCLT`](../../ParticleTargetCovariance.lean). Any bounded Borel total mark is allowed. The extra support condition applies only to ordinary records. [`targetEvidenceCLT`](../../ParticleTargetEvidence.lean) uses the **actual** target likelihood. Its bound on the encoded range follows from the point of maximum likelihood of the smooth witness and pointwise order preservation. The prior and likelihood identifications in [`Realizes`](../../RankLift.lean) fix the values used in the integral.

**First strict stop.** Let $g$ be bounded, Borel and strictly positive, and fix $\delta>0$. At the first $k\ge1$ with the post-replacement live remainder strictly less than $\delta$ times the accumulated dead sum, report the completed total of a possibly different bounded signed mark $f$. The [deterministic gap](../../ParticlePayoff.lean)
$$
 (1+\delta)\pi(C_tg)-\delta\pi(g)
$$
has a unique positive zero. The [index divided by $N$](../../ParticlePayoffGap.lean) converges in probability to this crossing. A fixed later horizon controls the exceptional late stops by high moments of the gap. [Substitution](../../ParticlePayoffTransfer.lean) preserves the root-$N$ limit since the centre $\pi(f)$ is constant in time.

[`jointStoppedCLT`](../../ParticlePayoffLaw.lean) and [`nativeJointStoppedCLT`](../../ParticleTargetStoppedLaw.lean) allow several payoffs and tolerances together with deterministic reports, with all mixed moments, scaled bias and covariance. The horizon must contain the deterministic crossings. It never caps the stopping search. [`targetStoppedEvidenceCLT`](../../ParticleTargetStoppedEvidence.lean) includes the almost sure first hit on each target row. [`scheduledStoppedEvidenceCLT`](../../ParticleEvidenceProjection.lean) gives the exact stopping clause of `RefreshConclusion`, including identification with the projected evidence variance. [The scheduled companions](../../ParticleScheduledCompanions.lean) cover the physical live, mass, log-clock and Taylor errors. The complete scheduled observation vector remains separate. The stopping-time result is consistency. Gaussian fluctuations of that time would require additional local regularity at the crossing.

**General scores.** For a standard Borel prior use [`RandomRank.evidenceCLT`](../../ParticleRandomRankEvidence.lean) at finitely many times or `evidencePathCLT` on the closed interval. A bounded score $L$ and signed products $Lf$ have the original prior integrals as centres. For a bounded strictly positive score [`stoppedScoreCLT`](../../ParticleRandomRankStopped.lean) uses $L$ for both strict stopping and evidence. [`Conull.jointStopped`](../../ParticleConullStopped.lean) permits different stopping and reporting marks. [P2](boundaries.md#p2-transfer-with-agreement-on-a-set-of-full-probability) gives the ordering convention.

**All completed indices.** [`Shrinking.gridTotal_uniform_bound`](../../ParticleShrinkingTotal.lean) and [`P.gridTotal_uniform_bound`](../../ParticleConullShrinkingTotal.lean) control any fixed absolute deviation of a bounded signed total over all $k\ge0$ with probability $O(N^{-p/2})$ for every positive integer $p$. The [smooth posterior ratio](../../ParticleShrinkingPosterior.lean) has the same guarantee. The [clock and evidence estimates](boundaries.md#shrinking-tolerances) hold for arbitrarily small positive tolerances. The Gaussian results above keep their fixed-horizon and fixed-tolerance assumptions.
