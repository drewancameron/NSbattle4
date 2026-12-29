# A Gaussian time limit with divergent moments below the mesh

**[A stronger counterexample is proved in Lean](time-ridge.md).** The two-dimensional ridge construction gives finite moments on every row, divergent actual variances below the mesh and convergent moments at each positive mesh ratio. The four-dimensional bump construction here is the earlier paper argument.

**Analytical counterexample.** The construction and rare event estimates below are on paper. The linked Lean results supply the sampler, the exact crossing and the weak limit.

One fixed smooth model and a positive deterministic sequence with $N\delta_N\to0$ give
$$
 \sqrt N(t_N-K/N)\Rightarrow G/Z,
 \qquad \mathbb E|t_N-K/N|^q\longrightarrow+\infty
 \quad\text{for every fixed }q>0.
$$
Here $K$ is the first strict hit after replacement, [`firstHitTime`](../../StoppedPathDelta.lean#L40) is $K/N$, $Z$ is the evidence and $G$ is the centered Gaussian with variance `lateVariance M` in the [joint limit](../../ParticleFineJoint.lean). Even the unscaled errors have divergent absolute moments. Expectations of nonnegative quantities take values in $[0,+\infty]$ throughout.

## A single model

Use the [smooth model](../../Challenge.lean#L62) in dimension four with $b=1$, proposal covariance $I$ and $T=1$. For every integer $j\ge2$ put
$$
 s_j=4^j,\qquad H_j=\exp(s_j^2-s_j),\qquad w_j=\exp(-s_j^2/4).
$$
Let $u$ be the first coordinate vector. For a smooth bump $0\le\phi\le1$ supported in the unit ball and equal to one on the half ball, take prior density
$$
 f(x)=c_0\left[e^{-\|x\|^2}+
 \sum_{j\ge2} H_j\sum_{r\in\{s_j,s_j-1\}}\phi((x-ru)/w_j)\right].
$$
The supports are disjoint and locally finite. Each bump contributes a constant times $H_j w_j^4=e^{-s_j}$ before normalization. The sum of their second moments is bounded by a constant times $\sum_j(s_j+1)^2 e^{-s_j}$. Thus $c_0$ exists and the density is smooth, positive everywhere and has finite second moment. Call the closed balls of radius $w_j/2$ about $s_j u$ and $(s_j-1)u$ the outer and inner cores. On both, $c_0H_j\le f\le 2c_0H_j$.

Set
$$
 V(x)=\|x\|^2+\sum_{j\ge2} e^{2s_j^2}(\|x\|-s_j+1/2)_+^4,
 \qquad L(x)=e^{-V(x)/2}.
$$
Each added term is convex by composition with a convex nondecreasing function, is $C^3$ across its threshold and vanishes near the origin. Local finiteness gives $V\in C^3$, Hessian at least $2I$, and minimum zero at the origin.

On the row of population $N=n+2$, abbreviate $s=s_N$, $H=H_N$, $m=\lfloor H\rfloor$. The $N$th outer core has $-\log L\ge e^{2s^2}/512\ge H$ since its $N$th positive part exceeds $1/4$. Its prior mass is at least $c_1 e^{-s}$, so at $z=e^{2s^2}/512$ the product $z^a c_1 e^{-s}$ diverges for every $a>0$. The [polynomial log tail condition](../../ParticleTimeMomentPrior.lean) fails at every positive exponent. On the inner core only earlier summands can contribute. Since $s_{N-1}=s/4$ for $N>2$, there
$$
 -\log L\le B_N:=s^2+Ns^4e^{s^2/8}=o(m/N).
$$
The same upper bound covers $N=2$, when there are no earlier summands. In particular every inner likelihood exceeds every outer one for large $N$.

## A delayed improvement

Set $\delta_N=e^{-3m}$. By [`gaussian_stopping`](../../ParticleShrinkingGaussian.lean) choose the exact fluid crossing $t_N$, so $t_N=3m-\log Z+o(1)$. This crossing theorem uses only the model assumptions and the positive shrinking sequence. The [strict weight bound](../../ParticleShrinkingIndex.lean) gives $e^{-K/N}<\delta_N/(1+\delta_N)$, hence $K/N>3m$ on every stream. [Existence](../../Challenge.lean#L275) holds on each row.

Require all $N$ initial labels to be in the outer core, then require the first acceptance at an event $k_0$ in $\{m+1,\ldots,2m\}$ with destination in the inner core. This is a measurable event of the initial positions and the first $2m$ event draws. Before this acceptance, rejections copy outer survivors and may tie the deleted likelihood. Every possible parent therefore lies in the same outer core, for every fresh deletion order including all ties.

Under the [original product noise and strict attempt](../../Challenge.lean#L150-L186), condition on the past, order and chosen parent $x$. With $g$ the standard Gaussian proposal density, the chance of any acceptance is at most
$$
 \int g(y-x)\min(1,f(y)/f(x))\,dy
 \le \|g\|_\infty/f(x)\le C/H.
$$
For an inner destination $y$ the strict test passes since $L(\mathrm{deleted})\le e^{-H}<e^{-B_N}\le L(y)$. Also $\|y-x\|\le2$ and the Metropolis factor is at least $1/2$. The chance of an inner acceptance is at least $c_2 w_N^4=c_2 e^{-s^2}$ for large $N$. The constants here and below are independent of $N$. Summing the disjoint first acceptance times after successive conditioning, the required event $E_N$ satisfies
$$
 \Pr(E_N)\ge (c_1 e^{-s})^N m(1-C/H)^{2m} c_2 e^{-s^2}
 \ge c_3(c_1 e^{-s})^N e^{-s}.
$$
Here $C/H<1$ for all large $N$, $m/H\to1$ and the rejection factor tends to $e^{-2C}$.

## Cost in physical time

Since $k_0\le2m<K$, the inner birth precedes the hit. After this birth the live maximum likelihood stays at least $e^{-B_N}$. Deleting a minimum leaves a maximum among the survivors since $N\ge2$. At the hit the live mean is thus at least $e^{-B_N}/N$. The first $k_0\ge m+1$ deletions are outer. In particular the first $m$ have likelihood at most $e^{-H}$, and the [remaining widths](../../Challenge.lean#L345) sum to at most $e^{-m/N}$. The [strict test](../../Challenge.lean#L226) now gives
$$
 e^{-K/N} e^{-B_N}/N
 <\delta_N(e^{-H}+e^{-m/N})\le 2e^{-3m-m/N}.
$$
Since $B_N+\log(2N)-\log Z+o(1)\le m/(2N)$ eventually, $K/N-t_N\ge D_N:=m/(2N)$ on $E_N$ for all large $N$. For each fixed $q>0$, the log of the lower bound $c_3(c_1 e^{-s})^N e^{-s} D_N^q$ is $q s^2-O_q(Ns)\to+\infty$. This proves the moment claim.

Here $2b/d=1/2$, so the [ratio](../../ParticleOccupancyStopTimeRate.lean) is $(1+3m-\log N)^{-1/2}\to0$. Apply [`submesh_time_law`](../../ParticleFineLaw.lean) with minimizer zero, $\delta_N>0$, $N\delta_N\to0$, the exact crossing above and ratio limit zero. It requires no further prior tail bound and gives the stated Gaussian limit. In particular $|K/N-t_N|\le1$ with probability tending to one. Even $\inf_{a\in\mathbb R}\mathbb E[(K/N-a)^2]\to+\infty$. If $|a-t_N|\le D_N/2$, use $E_N$ for a lower bound. Otherwise the error on the typical event is at least $D_N/2-1$. This infimum equals the variance whenever the row is square integrable.

The submesh choice ensures that the run must continue past $2m$ births. At $\delta_N=\rho/N$ the strict weight bound guarantees only a time of order $\log N$, so this construction gives no obstruction at a positive ratio. The [travel argument](time-travel.md) proves convergence of the first two scaled time moments in that regime.
