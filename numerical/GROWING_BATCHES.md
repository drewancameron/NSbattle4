# Two clocks for frozen batches

At $N=1024$ with $K=101$, the mean root-$N$ shift of the ideal log cutoff was **2.171** using $jK/N$ and **0.003** using $-j\log(1-K/N)$. The Monte Carlo standard error of either mean was 0.052. The two shifts use the same observations. Their difference is deterministic. The [clock calculation](../ParticleGrowingShift.lean) and [reciprocal-sum comparison](../ParticleGrowingHarmonic.lean) explain why the choice of clock matters.

[All 45 settings](growing_batches.csv) · [Simulator](growing_batches.py) · [Tests](test_growing_batches.py) · [Batch contract](../research/particle-landscape/splitting.md#c-a-batch-theorem-and-the-clock-to-use)

## Design

The prior and peak-one Gaussian likelihood are centered at zero in two dimensions with identity covariance. The mass rank is $z(x)=1-\exp(-\|x\|^2/2)$. Each of 512 independent replicates at each $N\in\{64,256,1024\}$ uses the same initial cloud across methods and widths. Subsequent streams are independent. A fresh random order breaks ties before each batch. All parents are sampled with replacement from the same surviving labels. For each child we use one of three rules.

* **Ideal** draws the rank uniformly below the cut and the direction uniformly on the circle. This is a conditional-draw benchmark.
* **Redraw** attempts one prior draw, retaining the seed unless the new rank is strictly below the cut.
* **G0** runs four random-walk Metropolis attempts with proposal covariance $I/8$, the strict cut and prior-density acceptance ratio. Every rejection counts.

Widths are $1,2,\lfloor\sqrt N\rfloor,\lfloor N^{2/3}\rfloor,N/2$. The last is a stress test outside the vanishing-fraction regime. Let $p=K/N$, $\Delta=-\log(1-p)$ and $j=\lfloor(\log 4)/\Delta\rfloor$. At the last completed batch we use its smallest deleted rank $q_j$. The two shift columns are sample means of $\sqrt N(-\log q_j-j\Delta)$ and $\sqrt N(-\log q_j-jp)$. For the ideal rule, the expected log cutoff is $j\sum_{i=0}^{K-1}(N-i)^{-1}$ by uniform order statistics. The largest absolute discrepancy from this benchmark across 15 ideal settings was 2.45 standard errors.

## Results at N = 1024

The covariance column is the sample cross-covariance of the two centered, root-$N$ scaled historical records at strict mass cuts $1/2$ and $1/4$. Each counts initialization and every birth, including copies. At cut $a$ we subtract $a+p\sum_{\ell=1}^j\min(1,a\exp(\ell\Delta))$ before scaling. The CSV also gives both means and marginal variances. Tie mass is the mean over replicates of the largest fraction of equal live ranks seen from initialization through the final update.

| Method | K | Batches | Log shift | Sequential shift | SE | Covariance | Tie mass | µs/call |
|---|---:|---:|---:|---:|---:|---:|---:|---:|
| ideal | 1 | 1418 | 0.041 | 0.062 | 0.052 | 0.671 | 0.001 | 33.862 |
| redraw | 1 | 1418 | 0.153 | 0.175 | 0.062 | 0.718 | 0.009 | 33.654 |
| G0 | 1 | 1418 | -0.003 | 0.018 | 0.058 | 0.868 | 0.002 | 12.361 |
| ideal | 2 | 709 | -0.011 | 0.033 | 0.050 | 0.615 | 0.001 | 17.383 |
| redraw | 2 | 709 | 0.172 | 0.215 | 0.062 | 0.741 | 0.009 | 19.672 |
| G0 | 2 | 709 | 0.009 | 0.053 | 0.059 | 0.858 | 0.002 | 6.605 |
| ideal | 32 | 43 | -0.002 | 0.684 | 0.053 | 0.673 | 0.001 | 1.140 |
| redraw | 32 | 43 | 0.069 | 0.755 | 0.062 | 0.717 | 0.009 | 1.143 |
| G0 | 32 | 43 | 0.048 | 0.735 | 0.059 | 0.850 | 0.002 | 0.440 |
| ideal | 101 | 13 | 0.003 | 2.171 | 0.052 | 0.651 | 0.001 | 0.401 |
| redraw | 101 | 13 | 0.036 | 2.203 | 0.062 | 0.717 | 0.009 | 0.395 |
| G0 | 101 | 13 | 0.064 | 2.231 | 0.059 | 0.803 | 0.002 | 0.166 |
| ideal | 512 | 2 | 0.032 | 12.393 | 0.063 | 0.537 | 0.001 | 0.116 |
| redraw | 512 | 2 | 0.042 | 12.404 | 0.071 | 0.541 | 0.009 | 0.110 |
| G0 | 512 | 2 | 0.099 | 12.460 | 0.064 | 0.496 | 0.003 | 0.065 |

Increasing $K$ changes the last completed time. The covariance entries therefore compare finite runs at the times given by `log_time`. The data alone cannot establish a common limit. The [sharp path theorem](../research/particle-landscape/splitting.md#growing-batches-in-lean) covers the square-root design for the prior-reversible schedules with the discrete center. The $N^{2/3}$ design admits a [fixed Borel counterexample](../research/particle-landscape/splitting.md#why-wider-batches-can-have-a-bias). That result leaves open the behavior of the two specific cuts used here.

The timing divides elapsed simulation time by the number of equivalent likelihood calls, $512(N+jKT)$ with $T=1$ for ideal and redraw. It includes sorting, proposals and tie diagnostics and excludes generation of the shared initial cloud. Vectorized rank calculations evaluate the potential directly. Timings depend on machine load and this full-sort implementation.

Run `python3 numerical/growing_batches.py` from the project root with NumPy. The default seed is 22072026. The saved run used NumPy 2.4.1. Replaying it reproduces the statistical columns with that generator.
