# A time distribution for common ancestry

[Research map](README.md) · [Family recursion](genealogy.md) · [Branching comparison](branching.md) · [Variance identity](efficiency.md) · [Threshold inversion](thresholds.md)

**Lean status.** [The deterministic identity](../../ParticleExcess.lean) gives the sum of the two ordered split products from time zero. The empirical split counts and reset-time law remain open.

**Proposed theorem G4.** The clock variance should be readable from the time at which two present lineages merge when followed backwards. It may even be possible to estimate the contribution from every interval of event times by simply resetting the family labels. This would connect the static NS variance to the particle literature on reproductive value, give an observable interpretation of [E1](efficiency.md), and identify the first-order dependence that remains between particles with *different* ancestors.

The [multicolour Fleming–Viot result of Tough](https://arxiv.org/pdf/2110.05049#page=4) and the [revised non-neutral coalescent analysis of Koskela et al.](https://arxiv.org/pdf/2406.16465#page=3) concern macroscopic ancestry on a rescaled time axis. Here there are only $O(N)$ single births and a typical pair has probability $O(1/N)$ of merging. The proposal is a deterministic limit of the empirical frequencies **after scaling by $N$**, throughout one bounded event-time interval. It does not assert a Kingman limit. The [second-order SMC preprint of Cérou, Héas & Rousset](https://arxiv.org/pdf/2612.13796#page=15) motivates keeping pairs of marks through the calculation.

## A measurable observable on the existing row

Use [G1's hypotheses and notation](genealogy.md) with a fixed terminal $t>0$, arbitrary fixed prior-reversible schedule, and two bounded Borel marks. At index $k_l=\lfloor Nl\rfloor$, $0\le l\le t$, give each of the $N$ live slots its own label. Thereafter the newborn inherits the label of the seed. At $k_t$ let $a_i(l)$ be the resulting label of slot $i$ and $X_i$ its position. Define
$$
 C_N(l,t;f,g)=\frac{1}{N-1}\sum_{i\ne j}
      1_{\{a_i(l)=a_j(l)\}} f(X_i)g(X_j).
$$
This is $N$ times the conditional marked expectation of an ordered distinct uniform pair. With both marks one, it counts pairs whose most recent split was at an event in $(k_l,k_t]$, with the displayed normalisation. The ancestor map across event $j$ sends the victim slot to the seed slot just before event $j$, and every surviving slot to itself. Thus repeated visits to a slot and complete rejections have unambiguous meanings. Set $C_N(t,t)=0$ exactly.

Use the deterministic constrained law $\mu_s$, full ordered move $P_s$ and supported response $w_s^f=U_{s,t}C_t f$, where $C_t$ cuts at $z<e^{-t}$. Target
$$
 \mathbb E\sup_{0\le l\le t}
 \left|C_N(l,t;f,g)-\int_l^t d_s^t(f,g)\,ds\right|^2\to 0,
 \qquad
 d_s^t(f,g)=\mu_s\!\left[w_s^f P_s w_s^g + w_s^g P_s w_s^f\right].
$$
The expectation is under `runLaw M.toSamplerData n`. Assert square integrability on every row. For nonnegative marks the integrand is nonnegative. With unit marks its value is twice the expected product of terminal responses of a stationary constrained parent and its offspring. Subtracting two yields the local contribution to the clock excess. In particular, writing $K_t(f,g)=$ `refreshXiCov` at $t$ on the two cut tests, the predicted total at $l=0$ is
$$
 K_t(f,g)+(1+t)\mu_t f\,\mu_t g-\mu_t(fg),
 \qquad \int_0^t d_s^t(1,1)\,ds=K_t(1,1)+t.
$$
At $t>0$ the denominator is at least $t$. Dividing interval counts by the total would give the conditional distribution of split time among related pairs. Declare zero if none occur. The probability of needing the fallback should vanish. For a nontrivial clock, the excess over the Poisson benchmark is the excess of this **total pair rate over $2t$**. A negative clock excess is compatible with a positive pair rate.

## Proof strategy

1. At a fixed $l$ redo the [G1 recursion](genealogy.md#proof-of-g1-by-a-family-record-recursion) starting at $k_l$. The initial term is the live average of $w_l^f w_l^g$. Apply the bounded Borel live LLN by nesting historical and live occurrences. No independence of these $N$ initial positions is available or required. Account for the partial initial cell of length at most $1/N$. The family moment recursion starts at one as before.
2. The new history contains the live cloud at reset plus every later birth. Old deleted occurrences are absent. At each $v\ge l$ the fraction of removed old deletions inside $C_v$ is bounded by the fraction of old deletions inside $C_l$. At $k_l$ the latter equals the positive part of the deterministic strict record count minus one, by nesting. Its row mean is $O(N^{-1/2})$. This controls the extra discrepancy even at the first cell. The full history still dominates all nonnegative strip tests.
3. The predicted raw family pair limit before discarding the diagonal is
$$
 D_l+\int_l^t D_s\,ds,\qquad D_s=\mu_s(w_s^f w_s^g).
$$
   The diagonal converges to $\mu_t(fg)$ and $N/(N-1)\to1$. The [fixed-prior product calculation](efficiency.md#e1-a-marked-variance-identity-with-a-sharp-scope) predicts $D'_s=D_s-d_s^t(f,g)$ a.e. and $D_t=\mu_t(fg)$. Integration gives the proposed interval law. This also shows why omitting either orientation of the parent and child would lose a factor or replace the ordered kernel by the wrong one.
4. For nonnegative marks $C_N$ decreases in $l$ for each run. Approximate by a finite grid using the continuity of the integral and a bound by the time-zero family second moment. Extend to signed marks by positive and negative parts. This yields uniformity over the reset time without estimating a new supremum of martingale errors.

**Predictions that would falsify the formula.** Under ideal refresh with a logged unused seed the density is $2$ for unit marks, by the ideal uniform victim calculation in [G1](genealogy.md). Under the identity kernel it is $2e^{t-s}$, with integral $2(e^t-1)$. For the [rank reflection](splitting.md) at $t=\log 2$ the predicted integral is about $1.25833$, below $2\log 2$. Compare empirical split histograms with *integrals over bins*, since a pointwise density theorem at a shrinking bandwidth would be stronger. A reverse traversal computes the counts in linear time for fixed marks. Start with each final mark in its own slot. At a reversed birth of slot $i$ from $p$, accumulate the two cross products of their current descendant sums in that event's bin, add slot $i$'s sums to slot $p$ and reset $i$ to zero. A pair is counted exactly once. This needs both the victim and the seed.

## What survives after conditioning on different families?

Take $f_0=f-\mu_t f$, $g_0=g-\mu_t g$ and sample an ordered distinct pair $I,J$ uniformly. Let $D$ mean different time-zero ancestors. Suppose the two scaled live means have limiting covariance $V_t(f,g)$, convergent second moments and vanishing scaled bias. At deterministic event time this is available for the original Gaussian schedule and continuous bounded leaves by [Solution](../../Solution.lean). For general schedules assume the requisite live projection. At the strict level hit use [A1](thresholds.md) and G1's uniformity in the *terminal* time, which is a separate requirement from uniformity in the reset time.

A proposed corollary is
$$
 \lim_N N\,\operatorname{Cov}(f(X_I),g(X_J)\mid D)
   = V_t(f,g)-K_t(f_0,g_0).
$$
Indeed, summing over all distinct pairs gives $V_t(f,g)-\mu_t(f_0g_0)$ for the scaled expectation of the centred product. The same-family part at reset zero is $K_t(f_0,g_0)-\mu_t(f_0g_0)$. Subtract, use $\Pr(D)=1-O(1/N)$, and note that the conditional biases differ from the unconditional ones by $O(1/N)$ by boundedness. Their scaled product vanishes. The covariance conditions on the event $D$ across the run and sampled pair. The different-family empirical centred product itself can remain random at this scale.

At the external hit $V_t(f,g)=K_t(f_0,g_0)$, so this correction vanishes for every pair of bounded Borel marks. At deterministic event time subtract the shell mean $\tau_{r_t} f$ in the live fluctuation. Put $d_f=\mu_t f-\tau_{r_t}f$ and likewise for $g$. The surviving correction becomes
$$
 d_f K_t(1,g_0)+d_g K_t(f_0,1)+d_f d_g K_t(1,1).
$$
For any finite family its matrix has rank at most two. Under ideal refresh with $f=g=z$ it is $t e^{-2t}/4$, the contribution of the shared random threshold. This comparison distinguishes dependence caused by selection of a common level from inheritance of the same initial seed. Vanishing of the first-order correction has no implication of exact independence.

## Numerical check of the split law

The [second C++ pilot](pairs.cpp) implements both traversals and checks equality of every final family count and the total number of distinct related ordered pairs on every run. From the repository root, run

~~~sh
c++ -O3 -std=c++17 research/particle-landscape/pairs.cpp -o /tmp/ns-pairs
/tmp/ns-pairs > /tmp/ns-pairs.csv
~~~

The [data](pairs.csv) use 10,000 runs per population and mechanism at $t=\log 2$, with fresh uniform deletion ties and uniform survivor seeds. The four quarters use endpoints $\lfloor Njt/4\rfloor$ for $j=0,\ldots,4$. For the mirror the predicted integral in the last $u$ units is $u+D(u)+\int_0^u D(v)dv$ using [the proposed reflection calculation](splitting.md#a-a-reversible-move-below-the-poisson-variance). For copying it is $2(e^u-1)$. Predictions are population limits. All reported Monte Carlo errors are sample standard deviations across runs divided by the square root of the replicate count. Random streams may vary between C++ libraries.

| Mechanism and sample | First quarter | Second | Third | Last |
|---|---:|---:|---:|---:|
| Copy, 64 | 0.6224 | 0.5251 | 0.4460 | 0.3767 |
| Copy, 1,024 | 0.6339 | 0.5333 | 0.4512 | 0.3774 |
| Copy, proposed limit | 0.6364 | 0.5352 | 0.4500 | 0.3784 |
| Mirror, 64 | 0.2787 | 0.3381 | 0.3663 | 0.3610 |
| Mirror, 1,024 | 0.2626 | 0.3204 | 0.3471 | 0.3508 |
| Mirror, proposed limit | 0.2574 | 0.3152 | 0.3396 | 0.3461 |

The mechanisms reverse the direction of the split profile. At $N=1024$ the mirror discrepancies are still about **10 to 25** estimated Monte Carlo standard errors. All four are smaller than at $N=64$. The experiment cannot distinguish slow convergence from a small error in the predicted limits. The proposed next numerical check is a grid of larger $N$ and levels strictly below $\log 2$, where the terminal set also includes pairs with both ranks inside.

For the marked test take $f_0=g_0=z-1/4$. The script estimates the expectation of the different-family product multiplied by $N$, retaining the indicator of different families. It also observes the same statistic at first strict clearance of $1/2$, capped at $2N$ with no misses observed. The different-family means at $N=1024$ were $0.08295\pm0.00207$ at fixed time versus $0.00195\pm0.00089$ at the hit under copying. Under reflection they were $0.05862\pm0.00149$ versus $-0.00069\pm0.00065$. The copy model predicts $(2-\log 2)/16=0.08168$ at fixed time by the identity-kernel covariance and zero at the hit. For reflection the hit prediction is also zero. The fixed-time marked reflection targets are left blank in the CSV. These checks concern two special rank kernels. The copy case at deterministic time still needs a live comparison for a rigorous interpretation of that prediction.
