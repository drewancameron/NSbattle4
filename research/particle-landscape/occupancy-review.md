# Moving sets at and below the population mesh

[Proof review](proof-review.md) · [Above the mesh](boundaries.md#moving-borel-subsets-at-the-stop) · [Mesh time law](endpoint-plan.md) · [Public examples](CheckExtensions.lean)

**Proved in Lean, 26 December 2026.** Import `ParticleExtensions` and open `ParticleReview.Shrinking`. The sampler is the original Gaussian walk, with a fixed proposal covariance and a fixed positive number of attempts. Each rejection consumes an attempt. Every live copy counts separately, including particles tied at the maximum rank.

## The occupancy criterion

Use prior rank $z$, post-replacement maximum $q_k$, prior $\pi$ and the first uncapped strict evidence stop $K$. Take deterministic positive tolerances $\delta_N\to0$ with $N\delta_N$ eventually bounded. Define
$$
 L_N=\log(1/\delta_N),\qquad
 R_N=1+\max(0,L_N-\log N),\qquad
 I_N(a)=\{z<a/(NR_N)\}.
$$
For a deterministic Borel set $D_N$ write $A=D_N\cap I_N(a)$ and $B=I_N(a)\setminus D_N$. The [definitions](../../ParticleOccupancyCuts.lean) use strict cuts even when the row has exact copies.

1. [`gaussian_occupancy_cutoff`](../../ParticleOccupancyCutoff.lean) gives, for every $\eta>0$, fixed $0<a<v$ such that eventually $\Pr(NR_Nq_K\notin[a,v))\le\eta$.
2. [`gaussian_occupancy_iff`](../../ParticleOccupancyLaw.lean) gives presence of a live label in $D_N$ at $K$ with probability tending to one if and only if for **every** fixed $a>0$,
   $$
    NR_N\pi(B)\exp\{-NL_N\pi(A)\}\longrightarrow0 .
    \tag{1}
   $$

There is no containment assumption on $D_N$. The exponential encodes divergence. Its role follows from the equivalent requirement that $NL_N\pi(A)$ exceed every fixed bound on sufficiently late rows where $NR_N\pi(B)$ exceeds a fixed positive threshold. The identity $NR_N\pi(A)+NR_N\pi(B)=a$ holds eventually.

| Regime | Equivalent test for every fixed $a>0$ |
|---|---|
| $L_N/R_N\to\infty$ | $NL_N\pi(A)\to\infty$ |
| $N\delta_N$ bounded above and away from zero | $NL_N\pi(D_N\cap\{z<a/N\})\to\infty$ |
| $L_N/R_N$ bounded | $NR_N\pi(B)\to0$ |

For the middle row combine `gaussian_occupancy_iff` with [`occupancy_condition_of_lower`](../../ParticleOccupancyRegimes.lean). Use [`mesh_occupancy_iff`](../../ParticleOccupancyLaw.lean) for $N\delta_N\to\rho>0$ and `mesh_occupancy_exact` for $\delta_N=\rho/N$. For $\delta_N=N^{-\alpha}$, $\alpha>1$, we have $R_N=1+(\alpha-1)\log N$, so the last row applies by [`gaussian_occupancy_power`](../../ParticleOccupancyPower.lean). The general test also handles sequences switching between regimes.

**A visit can be lost.** For $N\delta_N\to0$, [`submesh_annulus`](../../ParticleOccupancyAnnulus.lean) checks the interval $1/N\le z<2/N$ of prior mass exactly $1/N$. With probability tending to one a label is there at the earlier strict stop for tolerance $1/\sqrt N$. The strict stop index is antitone in the tolerance on every stream. At the actual hit $Nq_K\to0$, so the probability that any label is still there tends to zero.

## Reciprocal counts before clearance

Fix a strict rank cut $z<r$. Write $C_i$ for the [live count](../../ParticleOccupancyReciprocalCount.lean) after event $i$. While $q_i\ge r$ the victim is outside, even if $q_i=r$. All $C_i$ inside labels remain available as parents. The count increases by exactly the newborn indicator. Once full it stays full.

Condition on the initial cloud, the first $i$ complete blocks and the fresh order of event $i+1$. Apply [the kernel lower bound](../../ParticleLateCutoffDrift.lean) to each survivor. The [drift proof](../../ParticleOccupancyReciprocalDrift.lean) uses the weaker bound $p_i\ge (1-Cq_i) C_i/N$ for the conditional chance of an inside birth. It follows from the nonnegative kernel bound with divisor $N-1$. The constant $C>0$ depends only on the model.

On a prefix event $E$ at step $j$ with $C_j\ge m\ge2$, set $U_i=1/(C_i-1)$ before clearance and zero afterwards. An inside birth multiplies $U_i$ by at most $(C_i-1)/C_i$. Thus on $E$ before clearance
$$
 \mathbb E[U_{i+1}\mid\mathcal D_i]\le U_i(1-p_i/C_i)
 \le U_i\exp(-(1-Cq_i)/N).
$$
The inequality with the exponential holds at clearance too. [Weight and iterate](../../ParticleOccupancyReciprocalWeight.lean) on the same event. The multiplier for the next step uses only the ranks already observed. On incomplete paths $U_k\ge1/N$, so [`gaussian_reciprocal_bound`](../../ParticleOccupancyReciprocal.lean) gives
$$
 \Pr\left(E,\ q_k\ge r,\ \sum_{i=j}^{k-1}q_i/N\le D\right)
 \le \Pr(E)\frac{N}{m-1}\exp\big(-(k-j)/N+CD\big).
 \tag{2}
$$
The factor $\Pr(E)$ lets the proof use rare prefix events.

## A single comparison for all scales

Abbreviate $R=R_N$, $L=L_N$. For an eventual upper bound $U$ on $N\delta_N$, take $b_0=1+\max(0,U)$ and
$$
 j=\lfloor N(2+R/4)\rfloor,\qquad
 k=\lfloor N(\log N+R/2-b_0)\rfloor,\qquad
 u=\lfloor 2NL\rfloor .
$$
Eventually $j\le k\le K$ [on every stream](../../ParticleOccupancyStop.lean). The assigned weight at the comparison time exceeds the tolerance, which precludes an earlier strict stop. Also $j\le u$ eventually and [the probability of $K>u$ vanishes](../../ParticleOccupancyWindow.lean).

The [accumulated cutoff estimate](../../ParticleOccupancyAccum.lean) gives one fixed $D_0$ such that, outside an event of probability tending to zero,
$$
 \sum_{i=j}^{k-1}q_i/N\le D_0+R/(8C)
$$
simultaneously for all $R\ge1$ and nonnegative offsets. Indeed [`meshCutoff_tail`](../../ParticleMeshCutoff.lean) controls the sum through the first event beyond $2N\log N$. By monotonicity the maximum there is at most $D_0/(2\log N)$, eventually at most $1/(4C)$. At most $NR/2$ events remain in the sum.

Use (2) with this bound, including the rounding error. [`occupancy_clear_bound`](../../ParticleOccupancyAccumClear.lean) gives
$$
 \Pr(E,\ q_K\ge r)\le W e^{-R/8}\Pr(E)/(m-1)+o(1),
 \qquad W=\exp(3+b_0+CD_0).
$$
The exceptional probability is uniform in $E$, $m$ and $r$. In the other direction, $q_K<a/(NR)$ forces a full historical count by [`meshTotal_bridge`](../../ParticleMeshRank.lean). The [rare-visit bound](../../ParticleLateRareStop.lean) gives $\Pr(q_K<a/(NR))\le C'a+o(1)$ for every positive shrinking tolerance.

## Filling the cut while avoiding a set

Suppose $NL\pi(A)\le h$ and $NR\pi(B)\ge z_0>0$. After event $2N$ run $m$ blocks of length $l=\lfloor NR/(4m)\rfloor$, ending by $j$. For fixed $m$, eventually $l\ge NR/(8m)$. The [one-step bounds](../../ParticleOccupancyPrefix.lean) give avoidance probability at least $s=1-C_0\pi(A)$ until first entrance into $A$. If the cloud is inside the compact cut $q_i<e^{-1}$ and the target cut is incomplete, a birth in $B$ has probability at least $\beta=c\pi(B)$. Eventually $0\le\beta\le s\le1$.

Let $x_t(i)$ be the probability that $q_i<e^{-1}$, the history through $i$ avoids $A$, and $C_i\ge t$. The [recursion](../../ParticleOccupancyProgress.lean) is
$$
 x_t(i+1)\ge s x_t(i),\qquad
 x_{t+1}(i+1)\ge s x_{t+1}(i)+\beta[x_t(i)-x_{t+1}(i)].
$$
The second contribution comes from a disjoint set of streams on which the cut is incomplete. [Iteration](../../ParticleOccupancyBlock.lean) gives a factor at least $s^l(1-e^{-\beta l})$ per block. The factors require no independence. [Initial avoidance](../../ParticleOccupancySurvival.lean) costs at most a fixed exponential in $h$ and compact entry fails with vanishing probability. Thus the prefix event $E$ at $j$ in [`occupancy_growth`](../../ParticleOccupancyGrowth.lean) has a positive lower bound for every fixed $m$.

[Continue avoidance](../../ParticleOccupancyContinue.lean) through $u$ while retaining $E$. Subtract the bound on $E\cap\{q_K\ge a/(NR)\}$ and the probability of $K>u$. On the remaining streams every live label lies inside the cut and outside $A$, hence outside $D_N$.

Precisely, [`occupancy_fill`](../../ParticleOccupancyFill.lean) gives $H,c>0$ such that for each $h\ge0$ and $0<\theta<1$ there is a fixed $m$ for which
$$
 \Pr(q_K<a/(NR),\ D_N\text{ absent at }K)
 \ge \theta e^{-Hh}(1-e^{-cz_0/(8m)})^m-o(1).
$$
Choose $m$ so $W/(m-1)$ consumes at most $1-\theta$ of the continuation factor. Only then fix $a,z_0$ and the desired error. This order avoids comparing an absolute error of order $1/m$ to a rare event whose probability may be much smaller.

* **Upper tail.** Set $D_N=\varnothing$, $h=0$ and $z_0=a$. Take $\theta$ close to one, then $a$ large at that fixed $m$.
* **Necessity.** Failure of (1) gives a subsequence satisfying the two volume bounds with fixed $a,h,z_0$. [`gaussian_occupancy_miss`](../../ParticleOccupancyLaw.lean) gives a strictly positive miss probability along it.
* **Sufficiency.** Choose a small inner cut and a large outer cut from the two tails. [The deterministic alternative](../../ParticleOccupancyAlgebra.lean) says that on each sufficiently late row either the inner $NL\pi(A)$ exceeds any prescribed large constant or the outer $NL\pi(B)$ is below any prescribed small positive constant. In the first case use [protected entrance](../../ParticleModerateModeEntry.lean). In the second, with high probability $B$ is avoided through $u$ and the whole stopped cloud lies in the outer cut. [The proof](../../ParticleOccupancySufficient.lean) allows these cases to alternate.

## Time below the mesh

Assume $N\delta_N\to0$. Write $p=2b/d$ for the peak exponent of the model, $Z$ for the evidence, $t_N$ for the exact fluid crossing and
$$
 T_N=\sqrt N(t_N-K/N),\qquad J_N=\frac{\sqrt N}{(NR_N)^p}.
$$
Here $b$ is the likelihood parameter. The sign is fluid time minus observed time.

* [`submesh_time_iff` and `submesh_time_pivot_iff`](../../ParticleOccupancyStopTimeLaw.lean) show that a centered Gaussian limit of $T_N$ exists exactly when $J_N\to0$. The fitted G3 pivot is asymptotically standard normal under exactly the same condition. The raw variance in the limit is $V_\infty/Z^2$.
* For $d\le4b$ the condition holds automatically. For $d>4b$, $N^p(t_N-K/N)\to0$ in probability at every such tolerance.
* [`submesh_time_escape_iff`](../../ParticleOccupancyStopTimeEscape.lean) gives $T_N\to+\infty$ in probability exactly when $J_N\to\infty$. A bounded ratio on any subsequence leaves positive probability below some finite threshold there.
* For $d>4b$, the normal regime requires $R_N/N^{1/(2p)-1}\to\infty$. This includes sufficiently fast shrinking tolerances.

The [scaled fluid rank](../../ParticleOccupancyStopTimeRate.lean) satisfies $NR_Ne^{-t_N}\to0$. The two cutoff tails and peak geometry bound the observed likelihood deficit from above. For the other direction, [a very small deficit](../../ParticleOccupancyStopTimeDeficit.lean) would put at least half the labels in a small strict cut. The rare-visit bound makes this unlikely. The [corrected clock](../../ParticleLateStopClock.lean) and [a median comparison](../../ParticleOccupancyStopTimeMedian.lean) then exclude a centered Gaussian time limit on any subsequence with $J_N$ bounded away from zero. [The pivot argument](../../ParticleOccupancyStopTimeNecessary.lean) uses positivity of the fit with high probability. These are distributional statements. The distribution for a finite positive ratio is given below. [The first two moments](time-moments.md#other-stopping-scales) converge under `PriorLogTail`.

## The finer law below the mesh

**Proved in Lean, 26 December 2026.** Assume $N\delta_N\to0$ and keep the exact crossing and sign from the preceding section. At a likelihood peak $x_*$ with $V(x_*)=0$, let
$$
 \lambda=T\,g_\Sigma(0)/p_\pi(x_*),\qquad
 E\sim\mathrm{Exp}(\lambda),\qquad G\sim\mathcal N(0,V_\infty),\qquad
 D=c_M E^p .
$$
Here $T$ counts attempts per replacement, $g_\Sigma$ is the Gaussian increment density and $p_\pi$ is the prior density. The rate is [`fineRate`](../../ParticleFineHazardFactor.lean). The [peak coefficient](../../ParticleMeshHitResult.lean) is the negative $p$ power of the local ellipsoid mass. $E$ and $G$ are independent. Lean uses [`fineJointLaw`](../../ParticleFineJoint.lean) for the product law of $(D,G)$.

| Quantity | Limit | Lean theorem |
|---|---|---|
| Scaled maximum $NR_N q_K$ | $E$ | [`submesh_cutoff_law`](../../ParticleFineCollapse.lean) |
| Mean of $(NR_N z)^s$ over all live labels, $s>0$ | $E^s$, jointly with corrected evidence | [`submesh_moment_joint`](../../ParticleFineCollapse.lean) |
| Scaled deficit $-(NR_N)^p\log\overline L_K$ | $D$, jointly with corrected log evidence | [`submesh_deficit_joint`](../../ParticleFineDeficitJoint.lean) |
| $T_N$ for $J_N\to j<\infty$ | $jD+G/Z$ | [`submesh_time_law`](../../ParticleFineLaw.lean) |
| G3 statistic for $J_N\to j<\infty$ | $(ZjD+G)/\sqrt{V_\infty}$ | [`submesh_time_pivot_law`](../../ParticleFineLaw.lean) |
| $(NR_N)^p(t_N-K/N)$ for $1/J_N\to h<\infty$ | $D+hG/Z$ | [`submesh_time_inverse_law`](../../ParticleFineLaw.lean) |

In particular, for $J_N\to\infty$ the [peak-scale limit](../../ParticleFineLaw.lean) has distribution function $1-\exp[-\lambda(y/c_M)^{1/p}]$ for $y>0$ and zero for $y\le0$. For $j>0$ the G3 statistic retains a model-dependent shift. Its limit is standard normal exactly at $j=0$. [`submesh_endpoint`](../../ParticleFineEndpoint.lean) supplies a common exact crossing for the two finite-ratio conclusions.

**A critical sequence.** For $d>4b$, set $\gamma=1/(2p)-1>0$ and fix $B>0$. The [example](../../ParticleFineExample.lean) uses $\delta_N=\exp(1-BN^\gamma)/N$. Eventually $R_N=BN^\gamma$ and $J_N=B^{-p}$ exactly. Thus any prescribed positive finite ratio can occur. [Public calls](CheckExtensions.lean)

### From the first birth to the final cloud

1. **One birth.** Fix $r=a/(NR_N)$ and suppose the strict cut is still empty. At current maximum $q$ sufficiently small the [conditional probability](../../ParticleFineHazard.lean) of a newborn in this cut differs from $\lambda r$ by at most $Cq^{1/d}r$. For a surviving seed $v$ and proposed point $y$ the admitted move density relative to the prior is $g_\Sigma(y-v)/\max(p_\pi(y),p_\pi(v))$ inside the strict $q$ cut. [Local smoothness and rank geometry](../../ParticleFineHazardFactor.lean) put this density within $O(q^{1/d})$ of $g_\Sigma(0)/p_\pi(x_*)$, even for a seed with rank exactly $q$. Each partial walk started outside has entrance probability $O(r)$. The [integral of its rank test](../../ParticleFineHazardStep.lean) over the strict $q$ cut stays equal to $r$ by invariance. This gives a rejection term $O(qr)$ and yields [the factor $T$](../../ParticleFineHazardWalk.lean) after iteration. The survivor average conditions on the fresh deletion order.

2. **First entrance.** A [fixed number of sweeps](../../ParticleFinePrefix.lean) has vanishing probability of any hit in the $r$ cut. Choose that prefix long enough for the maximum to be small with high probability. [Iterating the conditional estimate](../../ParticleFineIterate.lean) to $k=\lfloor NR_Nu\rfloor$ costs at most $k\varepsilon r$ in absolute error once the relative error is at most $\varepsilon$. Both prefix failures are charged once. For fixed $a,u>0$, [`submesh_first_entry`](../../ParticleFineCutoff.lean) gives
   $$
    \Pr(C_k=0)\longrightarrow \exp(-\lambda a u).
   $$
   The [factorization](../../ParticleFineEntrance.lean) holds against every event approximable in probability by events on fixed prefixes. It gives absolute probability errors, with no division by a small prefix probability.

3. **Early entrance.** Fix $0<u<1$. Once there is one label, the conditional probability of an additional inside birth is at least $1/(2N)$ while the count is one and the maximum is small. [By time $N(1+u)R_N/2$](../../ParticleFineEarlyCopy.lean) two labels suffice to invoke the reciprocal bound. Compare with the integer part of $N(\log N+R_N-2)$, pathwise no later than $K$ eventually. Reuse the accumulated cutoff inequality at $2R_N$ with penalty parameter $C/(1-u)$. The [remaining failure bound](../../ParticleFineEarlyPair.lean) is $O(\exp(-(1-u)R_N/4))+o(1)$. Thus [an early hit followed by incomplete clearance](../../ParticleFineEarly.lean) has vanishing probability.

4. **Late entrance.** At $u=1$ the [immigration bound](../../ParticleFineLate.lean) gives
   $$
    \Pr(C_{\lfloor NR_N\rfloor}=0,\ C_K/N\ge\varepsilon)
      \le C_m N^{-m/2} + B_0 a/(\varepsilon R_N)
   $$
   for every fixed positive integer $m$, eventually. Only a vanishing fraction of labels can come from later entries on the event of no early hit.

5. **Transfer.** At level $a$, consider an event forced by clearance of each smaller fixed cut and requiring a positive fraction in each larger fixed cut. [`fine_transfer`](../../ParticleFineTransfer.lean) squeezes its probability from below using entry at $au$ by time $NR_Nu$ as $u\uparrow1$ and from above using entry at $s>a$ by time $NR_N$ as $s\downarrow a$. Both limits give $1-e^{-\lambda a}$. These comparisons apply to the [maximum](../../ParticleFineCutoff.lean), [positive moments](../../ParticleFineMoment.lean) and [log deficit](../../ParticleFineDeficit.lean). Each empirical moment is at most the corresponding power of the maximum. Their common limit and [ordering](../../ParticleFineOrdered.lean) imply that the gap vanishes in probability. For each $\varepsilon>0$, [the fraction](../../ParticleFineCloud.lean) at scaled distance greater than $\varepsilon$ below the maximum tends to zero in probability. This conclusion permits exceptional labels.

6. **Independence and time.** The root-$N$ fluctuation of the normalized remainder is approximated in $L^2$ by a completed total on a sufficiently long fixed prefix. The Gaussian limit has no atoms, so [its half-line events](../../ParticleFineEvidence.lean) satisfy the prefix approximation. The joint strict lower tails therefore converge to those of the product measure. [Half-open rectangles](../../ParticleFineRectangles.lean) give joint weak convergence. The [log transfer](../../ParticleFineLog.lean) leaves the Gaussian limit unchanged after multiplication by $Z$. The [fluid log deficit](../../ParticleFineFluid.lean) vanishes even on the $(NR_N)^p$ scale. The [exact clock identity](../../ParticleFineTime.lean) and [G3 consistency](../../ParticleFinePivot.lean) give the displayed distributions.

The [separate tail estimates](time-moments.md#tail-estimates-for-the-actual-time) give convergence of the first two time moments and variance under `PriorLogTail`. The [formal counterexample below the mesh](time-ridge.md) has a nondegenerate Gaussian limit and divergent variance even though every row has all positive moments.
