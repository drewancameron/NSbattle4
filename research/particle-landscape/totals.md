# A shorter route to completed totals with bounded Borel marks

[Research map](README.md) · [Ancestor covariance proposal](inference.md) · [Target spaces](boundaries.md)

**T1 is proved.** [The comparison](../../ParticleTotal.lean) for exact completed signed totals uses the integrated live error. [The joint law](../../ParticleJointLaw.lean) allows bounded Borel marks, includes both endpoints and gives all fixed mixed moments jointly with records and strict threshold reports. T2 and the full scheduled observation conclusion remain open.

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

- For paths, start with the decomposition before the last interchange. The weighted innovation is a continuous transform of the interpolated fixed innovation by summation by parts up to a vanishing mesh error. For the drift integral a uniform integrable bound on $\sup_s|\Xi_s^N(B_sg)|$ is available in principle from depth-one record words with leaves $g,1$. This gives a random Lipschitz bound. Target one common continuous limit for raw $J_1$ and uniform polygon, and uniform integrability for all fixed powers using the discrete bounds separately from the $L^2$ error. Check $H=0$, repeated tests, and $g=1$ where the total is exactly one.
- For an existing rank presentation, take $g=h\circ P.\mathrm{encode}$ where $h$ is a bounded measurable **target payoff**. Transport exact weights and realised values through the input coupling. The positive supported series for $B_sg$ involves only strict cuts and kernel actions, so it should intertwine pointwise by [`realizes_kernel_map`](../../RankBalance.lean) at each factor and [`mass_encode`](../../RankMass.lean). This gives a native target covariance using the target prior, deterministic restricted target laws and positive response, with no surface disintegration in the formula. For evidence take $h=L_{\rm target}$ itself and verify boundedness. Rank preservation alone does not identify likelihood values.
- With positive bounded Borel $h$ and a fixed tolerance, use [the uniform live LLN](../../ParticleFamilyLive.lean) on the smooth model. For a strictly positive likelihood a unique interior crossing follows from strict decrease of the deterministic remaining integral. Localise to a later fixed horizon, then transfer the total law by continuity and constancy of its centre. A joint stopping-*time* CLT additionally needs differentiability at the crossing and local fluctuation control of the remaining integral. At a jump in the likelihood quantile the one-sided slopes can differ. A blanket Gaussian time claim is unsafe.
