# A time distribution for common ancestry

[Research map](README.md) · [Family recursion](genealogy.md) · [Branching comparison](branching.md) · [Variance identity](efficiency.md) · [Threshold inversion](thresholds.md)

**G4 is proved.** Import `ParticleExtensions` and open `ParticleReview`. [`splitTimeGenealogy_integral`](../../ParticleG4.lean) gives the empirical law for ordered distinct pairs. [`splitProfile_uniform`](../../ParticleG4Profile.lean) also covers the proportion of related pairs whose split came after the reset. The [different-founder correction](../../ParticleG4DifferentHit.lean) vanishes at capped strict clearance. At deterministic times the [Gaussian shell term](../../ParticleG4DifferentGaussian.lean) can remain.

The [multicolour Fleming–Viot result of Tough](https://arxiv.org/pdf/2110.05049#page=4) and the [revised non-neutral coalescent analysis of Koskela et al.](https://arxiv.org/pdf/2406.16465#page=3) concern macroscopic ancestry on a rescaled time axis. Here there are only $O(N)$ single births and a typical pair has probability $O(1/N)$ of merging. G4 is a deterministic limit of the empirical frequencies **after scaling by $N$**, throughout one bounded event-time interval. It does not assert a Kingman limit. The [second-order SMC preprint of Cérou, Héas & Rousset](https://arxiv.org/pdf/2612.13796#page=15) motivates keeping pairs of marks through the calculation.

## A measurable observable on the existing row

Use [G1's hypotheses and notation](genealogy.md) with a fixed terminal $t\ge0$, arbitrary fixed prior-reversible schedule, and two bounded Borel marks. At index $k_l=\lfloor Nl\rfloor$, $0\le l\le t$, give each of the $N$ live slots its own label. Thereafter the newborn inherits the label of the seed. At $k_t$ let $a_i(l)$ be the resulting label of slot $i$ and $X_i$ its position. Define
$$
 C_N(l,t;f,g)=\frac{1}{N-1}\sum_{i\ne j}
      1_{\{a_i(l)=a_j(l)\}} f(X_i)g(X_j).
$$
This is $N$ times the conditional marked expectation of an ordered distinct uniform pair. With both marks one, it counts pairs whose most recent split was at an event in $(k_l,k_t]$, with the displayed normalisation. The ancestor map across event $j$ sends the victim slot to the seed slot just before event $j$, and every surviving slot to itself. Thus repeated visits to a slot and complete rejections have unambiguous meanings. Set $C_N(t,t)=0$ exactly.

Use the deterministic constrained law $\mu_s$, full ordered move $P_s$ and supported response $w_s^f=U_{s,t}C_t f$, where $C_t$ cuts at $z<e^{-t}$. The theorem on the original rows is
$$
 \mathbb E\sup_{0\le l\le t}
 \left|C_N(l,t;f,g)-\int_l^t d_s^t(f,g)\,ds\right|^2\to 0,
 \qquad
 d_s^t(f,g)=\mu_s\!\left[w_s^f P_s w_s^g + w_s^g P_s w_s^f\right].
$$
The expectation is under `runLaw M.toSamplerData n`. The square is integrable on every row. For nonnegative marks [the integrated target is antitone](../../ParticleG4Shape.lean). With unit marks its value is twice the expected product of terminal responses of a stationary constrained parent and its offspring. Subtracting two yields the local contribution to the clock excess. In particular, writing $K_t(f,g)=$ `refreshXiCov` at $t$ on the two cut tests, the total at $l=0$ is
$$
 K_t(f,g)+(1+t)\mu_t f\,\mu_t g-\mu_t(fg),
 \qquad \int_0^t d_s^t(1,1)\,ds=K_t(1,1)+t.
$$
For $t>0$ divide the unit-mark curve by its observed value at zero. [The normalized profile](../../ParticleG4Profile.lean) converges in the same norm to the integral divided by $K_t(1,1)+t\ge t$. With no related pairs, set the whole empirical curve to zero. [The probability of that event tends to zero](../../ParticleG4Unit.lean). [The limiting survival curve](../../ParticleG4Shape.lean) is continuous, decreases weakly from one to zero and takes values in $[0,1]$. The excess of the clock variance over $t$ is the excess of the **total pair rate over $2t$**.

## Proof in Lean

1. [`resetFamily`](../../ParticleG4Reset.lean) is the identity at $b=k_l$. Starting with event $b+1$ it updates the victim from the chosen survivor. [`splitPairs_eq`](../../ParticleG4Pairs.lean) subtracts the live diagonal and changes the divisor from $N$ to $N-1$. At $l=0$ [G1 gives the result directly](../../ParticleG4Zero.lean), and at $l=t$ the pair count is identically zero.
2. The [marked record](../../ParticleG4Record.lean) starts at the actual, dependent live cloud after event $b$ and contains only subsequent births. Its [size bound](../../ParticleG4Count.lean) starts at one at time zero and also charges pre-reset seed draws to their slots. This larger count controls all [integer moments](../../ParticleG4Moments.lean). At each deterministic cut either all deletions fail or all live sites pass. In the latter case removing pre-reset deletions only reduces the excess. Thus [the full count discrepancy](../../ParticleG4Incidence.lean) already controls the shorter history.
3. In the [product recursion](../../ParticleG4Recursion.lean), the initial terms are $w^f w^g$ evaluated at $b/N$ on the reset cloud. The remaining diagonal terms are birth products at $j/N$ for $b<j\le k_t$. The [conditional cross terms](../../ParticleG4Cross.lean) condition on completed history and the new order. The [drift](../../ParticleG4Drift.lean), [trim](../../ParticleG4Trim.lean) and [endpoint](../../ParticleG4Endpoint.lean) estimates control the residuals. The [live LLN and difference of two birth prefixes](../../ParticleG4Product.lean) account for the first partial cell without assuming independence at reset.
4. Write $D_s=\mu_s(w_s^f w_s^g)$. The [deterministic product rule](../../ParticleG4Diagonal.lean) gives $D_l+\int_l^t D_s\,ds=\mu_t(fg)+\int_l^t d_s^t(f,g)\,ds$. Both orientations matter for an ordered schedule. After [terminal transfer](../../ParticleG4Terminal.lean) and [the row moment upgrade](../../ParticleG4Upgrade.lean), subtract the diagonal. The fixed-reset result is `splitPairs_fixed`.
5. The marked weights may have either sign. Add a constant $c$ with $f(x)g(y)+c\ge0$. Every later reset refines the earlier families, so this shifted statistic and the unit statistic are antitone. [Finite brackets](../../ParticleG4Uniform.lean) and [continuity](../../ParticleG4Target.lean) control each supremum. Subtract $c$ times the unit curve. This gives uniformity over reset time for a fixed terminal time.

**Predictions that would falsify the formula.** Under ideal refresh with a logged unused seed the density is $2$ for unit marks, by the ideal uniform victim calculation in [G1](genealogy.md). Under the identity kernel it is $2e^{t-s}$, with integral $2(e^t-1)$. For the [rank reflection](splitting.md) at $t=\log 2$ the [limiting integral](../../ParticleMirrorWindow.lean) is $151/120$, below $2\log 2$. Compare empirical split histograms with *integrals over bins*, since a pointwise density theorem at a shrinking bandwidth would be stronger. A reverse traversal computes the counts in linear time for fixed marks. Start with each final mark in its own slot. At a reversed birth of slot $i$ from $p$, accumulate the two cross products of their current descendant sums in that event's bin, add slot $i$'s sums to slot $p$ and reset $i$ to zero. A pair is counted exactly once. This needs both the victim and the seed.

## What survives after conditioning on different families?

Take $f_0=f-\mu_t f$, $g_0=g-\mu_t g$ and a uniform ordered distinct pair $I,J$. Write $D$ for different time-zero ancestors. [The formal calculation](../../ParticleG4Different.lean) uses two independent uniform labels and conditions across the row and the pair. Different founders force different labels. Switching to sampling without replacement multiplies the probability and all numerators by $N/(N-1)$, which cancels in the conditional moments.

At deterministic time [`differentCov_fixed`](../../ParticleG4DifferentHit.lean) assumes only convergence of $N$ times the live-mean covariance to $V_t(f,g)$ beyond the G4 hypotheses. It gives
$$
 \lim_N N\,\operatorname{Cov}(f(X_I),g(X_J)\mid D)
   = V_t(f,g)-K_t(f_0,g_0).
$$
The [finite-row expansion](../../ParticleG4DifferentLimit.lean) keeps both conditional marginals. Their product cancels the mean terms exactly, so no scaled-bias premise is required. The different-family empirical centred product itself can remain random at this scale.

At the [capped strict hit](../../ParticleG4DifferentHit.lean) for $0\le t<H$, including the cap fallback, $V_t(f,g)=K_t(f_0,g_0)$, so this correction vanishes for every pair of bounded Borel marks. For the [original Gaussian walk](../../ParticleG4DifferentGaussian.lean) at deterministic time $t>0$ and base marks in `Tests`, subtract the shell mean $\tau_{r_t} f$ in the live fluctuation. Put $d_f=\mu_t f-\tau_{r_t}f$ and likewise for $g$. The surviving correction becomes
$$
 d_f K_t(1,g_0)+d_g K_t(f_0,1)+d_f d_g K_t(1,1).
$$
For any finite family [`shellCorrection_rank`](../../ParticleG4DifferentGaussian.lean) bounds its rank by two. Under ideal refresh with $f=g=z$ it is $t e^{-2t}/4$, the contribution of the shared random threshold. This comparison distinguishes dependence caused by selection of a common level from inheritance of the same initial seed. Vanishing of the first-order correction has no implication of exact independence.

## Numerical check of the split law

The [second C++ pilot](pairs.cpp) implements both traversals and checks equality of every final family count and the total number of distinct related ordered pairs on every run. From the repository root, run

~~~sh
c++ -O3 -std=c++17 research/particle-landscape/pairs.cpp -o /tmp/ns-pairs
/tmp/ns-pairs > /tmp/ns-pairs.csv
~~~

The [data](pairs.csv) use 10,000 runs per population and mechanism at $t=\log 2$, with fresh uniform deletion ties and uniform survivor seeds. The four quarters use endpoints $\lfloor Njt/4\rfloor$ for $j=0,\ldots,4$. For the mirror the [limiting integral](../../ParticleMirrorProfile.lean) in the last $u$ units is $u+D(u)+\int_0^u D(v)dv$ using [the reflection formula](splitting.md#a-a-reversible-move-below-the-poisson-variance). For copying it is $2(e^u-1)$. Predictions are population limits. All reported Monte Carlo errors are sample standard deviations across runs divided by the square root of the replicate count. Random streams may vary between C++ libraries.

| Mechanism and sample | First quarter | Second | Third | Last |
|---|---:|---:|---:|---:|
| Copy, 64 | 0.6224 | 0.5251 | 0.4460 | 0.3767 |
| Copy, 1,024 | 0.6339 | 0.5333 | 0.4512 | 0.3774 |
| Copy, proposed limit | 0.6364 | 0.5352 | 0.4500 | 0.3784 |
| Mirror, 64 | 0.2787 | 0.3381 | 0.3663 | 0.3610 |
| Mirror, 1,024 | 0.2626 | 0.3204 | 0.3471 | 0.3508 |
| Mirror, proved limit | 0.2574 | 0.3152 | 0.3396 | 0.3461 |

The mechanisms reverse the direction of the split profile. At $N=1024$ the mirror discrepancies are still about **10 to 25** estimated Monte Carlo standard errors. All four are smaller than at $N=64$. The [larger experiment](rates-and-diagnostics.md#held-out-mirror-check) compares corrections at three terminal levels and retains the paired quarters through $N=16384$.

For the marked test take $f_0=g_0=z-1/4$. The script estimates the expectation of the different-family product multiplied by $N$, retaining the indicator of different families. It also observes the same statistic at first strict clearance of $1/2$, capped at $2N$ with no misses observed. The different-family means at $N=1024$ were $0.08295\pm0.00207$ at fixed time versus $0.00195\pm0.00089$ at the hit under copying. Under reflection they were $0.05862\pm0.00149$ versus $-0.00069\pm0.00065$. The copy model predicts $(2-\log 2)/16=0.08168$ at fixed time by the identity-kernel covariance and zero at the hit. For reflection the hit prediction is also zero. The fixed-time marked reflection targets are left blank in the CSV. These checks concern two special rank kernels. The copy case at deterministic time still needs a live comparison for a rigorous interpretation of that prediction.
