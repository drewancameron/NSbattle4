# One smooth sampler with two different time-moment limits

[Lean statements](../../ParticleTimeTrap.lean) · [Public examples](CheckExtensions.lean) · [General time formulas](time-moments.md) · [Proof plan](../../ParticleTimeTrap.lean)

**Proved in Lean, 28 December 2026.** Fix any positive integer $k$. The same two-dimensional prior, likelihood, proposal and attempt count give both conclusions below. Only the tolerance sequence changes. Write $N=n+2$, $K$ for the first strict uncapped evidence hit, $\tau_N=K/N$, $t_N$ for the exact fluid crossing and $Z$ for the evidence.

* **At a positive mesh ratio** $N\delta_N\to\rho>0$, the [first two moments and variance](../../ParticleTimeTrap.lean) converge on the scale of the weak law. For $k\ge2$ this is $N^{1/k}$, with strictly positive limiting variance. For $k=1$ the scale is $\sqrt N$. The prior has no finite positive moment of $|\log L|$ for any $k$.
* **Below the mesh** take $H_N=e^{(N-1/2)^4}$, $m_N=\lfloor H_N e^{-N}\rfloor$ and $\delta_N=e^{-3m_N}$. Then $N\delta_N\to0$ and
  $$
  \sqrt N(t_N-\tau_N)\Rightarrow\mathcal N(0,V_\infty/Z^2),
  \qquad 0<V_\infty/Z^2,\qquad
  \operatorname{Var}(\tau_N)\longrightarrow+\infty.
  $$
  For every real $q>0$ and **every** deterministic $a_N$, each $\mathbb E|\tau_N-a_N|^q$ is finite and these unscaled moments tend to infinity. This includes the row expectation and the exact crossing.

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use `trapFamily_law hk` with `hk : 0 < k` for the second conclusion. For the first use `trapFamily_mesh_endpoint hk hk₂ hδ hr hρ` with `hk₂ : 2 ≤ k`, or `trapFamily_one_mesh hδ hr hρ` for $k=1$. Apply `trapFamily_mesh_variance` to the crossing supplied by `trapFamily_mesh_endpoint` to get positivity and convergence of the actual scaled variance for $k\ge2$. The [earlier four-dimensional construction](time-moment-example.md) is a separate analytical example.

## A fixed model for each exponent

For $x=(s,z)$ the [unnormalized density](../../ParticleTimeTrapDefs.lean) is
$$
 h(s)\exp[-(e^{s^2}h(s)z)^2],\qquad h(s)=e^{(s-1/2)^4}.
$$
Changing the second coordinate to $w=e^{s^2}h(s)z$ yields a density proportional to $e^{-s^2-w^2}$. This proves [normalizability and the spatial second moment](../../ParticleTimeTrapDensity.lean). The [normalized prior](../../ParticleTimeTrapModel.lean) is smooth and strictly positive.

Set $V_0(x)=\|x\|^2+2(e^{s^4}-1)$, $V_k(x)=2((1+V_0(x)/2)^k-1)$ and $b=1/k$. The [base Hessian](../../ParticleTimeTrapPotential.lean) dominates $2I$ and the [power change](../../ParticleTimeTrapPower.lean) preserves strong convexity. The minimum is at zero. Thus
$$
 V_0/2\le -\log L=(V_k/2)^{1/k}\le1+V_0/2 .
$$
Use the [Gaussian row](../../ParticleTimeTrapFamily.lean) with identity proposal covariance and one Metropolis attempt. Values $k=1$, $k=2$ and $k\ge3$ give $d<4b$, $d=4b$ and $d>4b$, respectively.

## A rare delay

Let $A_s$ be the [rectangle](../../ParticleTimeTrapBox.lean) with first coordinate in $[s,s+e^{-s^2}]$ and second coordinate in $[0,e^{-(s+1)^2-(s-1/2)^4-1}]$. Its density is between positive constant multiples of $h(s)$, so [its prior mass](../../ParticleTimeTrapMass.lean) is at least $e^{-10s^2}$ for large $s$. On row $N$ take $A=A_N$ and $B=A_{N-1}$. The [distance between any two points](../../ParticleTimeTrapGeometry.lean) in the respective rectangles is at most two. Write $m=m_N$ and $B_N=1+2e^{(N-3/4)^4}$. On $A$, $-\log L\ge e^{N^4}\ge m$. On $B$, $-\log L\le B_N$.

Start with all labels in $A$. While the cloud stays there the probability of a birth in $A$ is at least $1-C/H_N$, and the probability of a birth in $B$ is at least $c\pi(B)/H_N$. The [kernel calculation](../../ParticleTimeTrapKernel.lean) uses the Gaussian density floor within distance two, the prior density bounds and the strict inequality against every possible victim. The [conditional calculation](../../ParticleTimeTrapEvent.lean) includes every tied survivor and the fresh order. Sum disjoint first exits to $B$ at births $m+1,\ldots,2m$. The [resulting lower bound](../../ParticleTimeTrapCost.lean) is
$$
 \pi(A)^N m(1-C/H_N)^{2m} c\pi(B)/H_N\ge e^{-50N^3}.
$$

For this tolerance $K/N>3m$ pathwise, so the inward birth occurs before stopping. The [pathwise delay proof](../../ParticleTimeTrapPath.lean) uses the first $m$ low deletions, the remaining weights and the surviving live maximum. The strict test forces
$$
 \tau_N\ge 3m+m/N-B_N-\log(2N).
$$
Since $t_N=3m-\log Z+o(1)$, the [scale comparison](../../ParticleTimeTrapScale.lean) gives [`trapFamily_delay`](../../ParticleTimeTrapRare.lean),
$$
 \Pr(\tau_N-t_N\ge e^{N^4/4})\ge e^{-50N^3}.
$$
The [typical event](../../ParticleTimeTrapLimit.lean) $|\tau_N-t_N|\le1$ has probability tending to one. A deterministic center within half the large delay of $t_N$ incurs a large loss on the rare event. Every other center incurs a large loss on the typical event. This proves [divergence even after taking the infimum over all centers](../../ParticleTimeTrapRisk.lean). The [submesh ratio tends to zero](../../ParticleTimeTrapSubmesh.lean) for each fixed $k$, which gives the Gaussian weak limit.

## Why all fixed-row moments are finite

**This part holds for every smooth model in the project.** Fix a population, a positive tolerance and the original Gaussian proposal with $T$ attempts. [`firstHitTime_abs_integrable M hδ n a hq`](../../ParticleTimeHoldLaw.lean) gives $\mathbb E|K/N-a|^q<\infty$ for every real $a$ and $q>0$. The proof needs a chance to stop after each completed history, even when the current likelihoods are arbitrarily small.

For a label at $x$, write $F_x(u)=\Pr(L(x+e)\le u)$ for the [proposal CDF](../../ParticleTimeWideBase.lean). Convexity of $V$ and symmetry of $e$ give $F_x(L(x))\ge1/2$. Indeed at least one of $x+e,x-e$ has likelihood at most $L(x)$.

1. **Prepare the cloud.** Track a label with the highest live likelihood $H=L(x)$. Until every label has $F_x(L)\ge\varepsilon$, request a birth $y$ with $L(y)\le H$ and $F_x(L(y))\ge\varepsilon$. Given this seed, the chance of success is bounded below independently of $x$ and the deletion threshold. To see this, constrain each proposed displacement to the unit ball and require a nonincreasing likelihood. By symmetry these conditions have probability at least half the Gaussian mass of the unit ball. For a proposal from $x$, the chance of falling below the CDF threshold is at most $\varepsilon$. [Translation of the Gaussian density](../../ParticleTimeWideProposal.lean) increases this bound by at most a fixed factor within $T$ unit steps of $x$. Choose $\varepsilon>0$ small enough. A rejection keeps a point already in the band, and an acceptance remains inside it. [Iteration](../../ParticleTimeWideKernel.lean) gives a positive lower bound for the entire walk.
2. **Preserve the highest likelihood.** Once every label clears that threshold, every attempt from $x$ has probability at least $\varepsilon$ to propose at or below the victim likelihood. The strict cut then rejects. Request a birth at likelihood $H$. If the tracked label itself is deleted, all likelihoods are tied, so any survivor gives the same bound by symmetry at its own location. A [count of labels below the threshold](../../ParticleTimeWidePath.lean) drops at each preparatory birth until it reaches zero. After at most $N$ such births the second phase applies. A further $N$ births at $H$ [make all live likelihoods equal](../../ParticleTimeHoldPath.lean).
3. **Force the strict test.** Maintain $H$ for $m=\lceil N(1+\log((1+\delta)/\delta))\rceil$ more births. The last $m$ deletions alone give the strict inequality because $e^{-m/N}<\delta/(1+\delta)$.

For each of the first $2N$ births, the [conditional probability](../../ParticleTimeWideStep.lean) of success is at least $\eta/N$ for a constant $\eta\in(0,1]$ depending only on the model. This includes the choice of surviving seed. Among runs still active at the block start, at least a fraction $1/N$ have a common highest label. Allow one extra step to pay for choosing that label. **For the final $m$ births every survivor works.** The lower bound per birth becomes $\eta$. With $l_N=2N+m+1$, [iteration over blocks](../../ParticleTimeWideBlock.lean) yields [`firstHitTime_geometric M`](../../ParticleTimeHoldLaw.lean),
$$
 \Pr(K>j l_N)\le (1-p_N)^j,\qquad
 p_N=(\eta/N)^{2N+1}\eta^m .
$$
This gives [all integer moments](../../ParticleTimeHoldMoment.lean) on each row. The bound deteriorates with the row. It suffices for the [ordinary variance](../../ParticleTimeTrapVariance.lean) and [absolute moments of every positive real order](../../ParticleTimeTrapReal.lean) in the divergence theorem.

## Why moments converge at a positive mesh ratio

The [single-moment and volume estimates](time-volume.md#when-convergence-follows) weaken the sufficient hypotheses below. The earlier argument still applies directly to the ridge family.

Let $N\delta_N\to\rho>0$ and take the exact crossing. Assume [`PriorDoubleLogTail M`](../../ParticleTimeDoubleLog.lean), meaning that for every $p>0$ and all sufficiently large $z$ depending on $p$,
$$
 \pi\{|\log L|\ge z\}\le (\log z)^{-p}.
$$
One way to check this is [`priorDoubleLogTail_of_moments M hi`](../../ParticleTimeDoubleMoment.lean). It suffices that $\log(1+|\log L|)$ has every positive prior moment. At order $p+1$, Markov's inequality absorbs the moment constant for large $\log z$.

* For $d\ge4b$ and $V(x_*)=0$, use [`mesh_time_moments_of_double_log M hx hδ hr hρ ht hdim hdbl`](../../ParticleTimeDoubleMesh.lean). The same file gives `mesh_time_bias_variance_of_double_log` for the explicit formulas and `mesh_time_variance_of_double_log` for strict positivity.
* For $d<4b$ use `mesh_time_gaussian_moments_of_double_log M hδ hr hρ ht hdim hdbl` with the Gaussian limit on the $\sqrt N$ scale.

The [two estimates](../../ParticleTimeDoubleMesh.lean) control different ranges of $y$ for the late part of $\sqrt N|t_N-\tau_N|$ on $\{\tau_N>t_N+2\}$.

1. For $y\ge e^{cN\log N}$ with a large model constant $c$, the scaled delay exceeding $y$ requires $K\ge y$. At a positive mesh ratio $m\le4N\log N$ eventually. Since the final $m$ steps have no seed selection cost, $-\log p_N=O(N\log N)$. The [geometric tail](../../ParticleTimeDoubleFar.lean) bounds the probability by $1/y^3$.
2. For $1\le y\le e^{cN\log N}$, apply the [lower-tail argument](../../ParticleTimeHoldLower.lean) for completed totals. For $N^3\le z\le e^{cN\log N}$ the prior bound at order $4c+1$ makes the probability of missing all good initial seeds at most $(\log z)^{-4cN}\le z^{-4}$. Indeed $\log z\le cN\log\log z$ eventually. If $\log z\le N$, use $\log\log z\ge1/c$. Otherwise use $\log\log z\ge\log N$. The [logarithmic bracket](../../ParticleTimeDoubleLog.lean) gives a cubic tail through the same cutoff.

[Combine the bounds](../../ParticleTimeHoldTail.lean) with the [regular part](../../ParticleTimeMomentBound.lean) and transfer the moments of the weak limit. The proof uses the two estimates on the same original row, with no truncation of the run.

## Other shrinking tolerances

For some $a>0$, suppose $\pi\{|\log L|\ge e^{u^2}\}\le e^{-au}$ eventually. This is [`PriorLogSqrtTail M`](../../ParticleTimeHoldTail.lean). It [implies the double logarithm bound](../../ParticleTimeDoubleImp.lean) and [follows from `PriorLogTail`](../../ParticleTimeHoldMesh.lean). The [ridge family](../../ParticleTimeTrapTail.lean) satisfies it with $a=1/8$ by a finite prior moment of $e^{\|x\|^2/2}$. Conversely the mass of $A_s$ at threshold $e^{s^4}$ rules out `PriorLogTail`.

With this stronger tail bound, [`time_moments_of_log_sqrt_tail`](../../ParticleTimeHoldMesh.lean) transfers a given weak law at any power $0<p\le\min(1/2,2b/d)$ for a positive shrinking sequence, exact crossing and $\log((1+\delta_N)/\delta_N)\le\sqrt N/2$ eventually. Use the same split at $e^{cN^2}$ with $c>0$ small. The [initial miss estimate](../../ParticleTimeHoldLower.lean) applies through that threshold, and the [geometric bound](../../ParticleTimeHoldFar.lean) applies beyond it since the block length is eventually at most $N^{3/2}$. The tolerance sequence used for divergence lies outside this range.

**Positive mesh ratio.** The [unrestricted Lean theorem](../../ParticleTimeModelEndpoint.lean) now gives moment convergence at positive limiting ratios for every model. The family above shows that even a Gaussian weak limit and finiteness of all moments on every row can coexist with divergent actual moments below the mesh. The [travel argument](time-travel.md) uses the positive lower bound on the mesh ratio to control the cost of holding until the hit.
