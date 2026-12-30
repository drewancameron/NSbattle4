# Growing conditional pools and one shared auxiliary

[Public contracts](GrowingPoolTargets.lean) · [Examples](CheckExtensions.lean#L4561) · [Fixed pools](pool-laws.md) · [Exact redraws](slice-laws.md) · [Handoff](next-session.md)

Let $N=n+2$ and let $m=m_n$ count **fresh candidates**, in addition to the parent. One auxiliary $w\sim D_x$ is drawn from the chosen parent $x$ at each replacement. All $m$ candidates use the same $Q_w$. The exact sampler draws from $Q_w$ conditioned on the strict rank cut. A null section keeps the parent.

**What follows from which assumptions**

The first row uses a bounded nonnegative score with positive prior mass above zero. For retained flags assume a uniform marginal rank, positive weight for each flag, positive conditional passing mass at every positive cut, and agreement almost surely of the positive score set with a strict rank prefix. The random flag entry uses the specific binary example below.

| Setting | Sufficient growth | Conclusion |
|---|---|---|
| Full prior, finite retained flags with positive conditional masses, or the [random flag](../../ParticleSharedInverse.lean) | $N^{d+1}/(m+1)\to0$ | Common stopped Gaussian limits for bounded totals and posterior contrasts |
| Arbitrary measurable implementations [`Shared.Draws`](../../ParticleSharedCoupling.lean) | One [existential threshold](../../ParticleSharedDiagonal.lean) per row, chosen before scores | Agreement to every inverse population power on fixed horizons. Transfer of any proved exact inference |
| Joint disintegration with atomless conditional ranks | $m+1\ge N^{d+1}e^{A\sqrt{\log N}}$ eventually for each fixed $A$ | Quantitative agreement on fixed horizons without a section floor. For a uniform rank and a score positive on a strict initial rank interval, [stopped comparison and consistency](section-laws.md) without a band bound |
| Same disintegration and an exact inference theorem | Same growth | Transfer of the stopped Gaussian laws, also for finite deadlines |

Here $d=0$ means `moments = false`, giving vanishing error. For $d=1$ the error is $o(1/N)$, enough to transfer the actual scaled bias and variance of bounded reports. The rates are sufficient. The proof gives no converse. Each Gaussian law is marginal for a fixed bounded measurable mark. The exact sampler fixes the limiting variance for its pool comparison.

## Using the public results

A bounded nonnegative score of positive mean may have atoms. [`Growing.score`](../../ParticleGrowingPrior.lean) uses a carried tie uniform. After `obtain ⟨J,hJ,law,hits,h⟩ := Growing.score π hm hL h0 hb ha`, use `obtain ⟨t,exactStop,poolStop,reports⟩ := h.physical hδ`. Both centres use the original physical prior. The same crossing $t$ works for every bounded mark supplied to `reports`. For atomless scores use `Growing.atomless`. For ranks already uniform use `Growing.ranked`.

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview

example : Growing.Full false (fun n => (n+2)^2) unitDraw
    (RandomRank.scoreRank unitDraw TwinPeaks.score) TwinPeaks.score 1 :=
  TwinPeaks.growing Growing.Fast.quadratic
~~~

For the actual scaled moments use `Growing.Fast.cubic` or any `Growing.Fast true m`. The [triangular array](../../ParticleGrowingTransferDefs.lean) lets the random input space change with $m_n$. The reports use the first strictly negative gap after a replacement. They use index zero on a miss and the totalised ratio on a zero denominator. The same limits hold through any finite deadlines whose horizon eventually exceeds $t$ by a fixed margin. See the [posterior moment check](GrowingPoolTargets.lean#L92).

For the [two-flag plateau](../../ParticleSharedFlag.lean), `obtain ⟨S⟩ := Shared.Flag.available` gives a measurable implementation. Use `Shared.Flag.growing_fast S hm`. One fair coin chooses between the full prior and retention of the parent's flag. The two flag-conditioned passing masses at the half cut are $3/4$ and $1/4$. Averaging over that coin gives $5/8$ and $3/8$. [Local representation](../../ParticleSharedRefresh.lean) proves the exact inference input by adding a sequence of reversible attempts with the prescribed probability of at least one full refresh. [`Slice.Example.growing`](../../ParticleGrowingPrior.lean) covers deterministic retention.

## The labelled coupling

At the current cloud, draw the order and the survivor slot exactly as in the direct algorithm. Conditional on this past, the realised victim cut $a$, the chosen parent and the fresh auxiliary, set $s=Q_w\{z<a\}$. Give one vote to the parent even if $z(x)=a$, and one vote to every strictly passing candidate, including repeated locations. Keep every other survivor.

1. When a fresh index wins, use its point for both samplers. When the parent wins, the comparison sampler spends an independent uniform on an exact section draw. [The index calculation](../../ParticleGrowingIndex.lean) gives the exact marginal. Testing equality of points would miscount votes.
2. The parent wins with probability $h_m(s)=\mathbb E[1/(1+\mathrm{Bin}(m,s))]$. For $s>0$ this equals $(1-(1-s)^{m+1})/((m+1)s)$. At zero both samplers keep the parent. The [disagreement charge](../../ParticleSharedCharge.lean) is zero there, even though the parent wins with probability one.
3. [Fresh-event independence](../../ParticleGrowingCoupling.lean) gives a sum of charges at the actual selected parents along the **exact** path. The two [history identities](../../ParticleSharedCoupling.lean) then recover each implementation on its own noise space. Agreement includes all labels, orders and parent slots through the indicated entry.

For the full prior, stop the comparison when a cut leaves $[c,1]$ with $0<c<e^{-H}$. The probability of failure through $\lfloor NH\rfloor$ is at most the exact escape probability plus $\lfloor NH\rfloor/((m+1)c)$. The escape and deadline miss estimates are smaller than every inverse power, for $H$ past the crossing. For finite retained flags take the minimum passing mass at $c$. More generally [`Shared.InverseBound`](../../ParticleSharedInverse.lean) allows a uniform bound on the **average reciprocal** of the passing mass given each parent and cut on each band. Set the reciprocal to zero on null sections. The weaker lower bound on average mass used for stopping does not supply this estimate, as [`Shared.Square.no_inverse`](../../ParticleSharedSquareGap.lean) shows.

For arbitrary kernels the [prefix limit](../../ParticleSharedPath.lean) follows by bounded convergence at fixed row and prefix, including atoms and null sections. `S.diagonal π` chooses a single eventual threshold before the score, tolerance and marks. It transfers `Slice.Inference` for the exact sampler. With only almost sure hitting, `S.simultaneous` allows an arbitrary positive tolerance floor and error budget on each row. These choices give no explicit count of candidates.

## Arbitrarily small sections

For quantitative bounds suppose $\pi(dx)D_x(dw)=\eta(dw)Q_w(dx)$ and each conditional rank law is atomless. No marginal uniformity is needed for the following prefix inequality. With $p>1$, $q=p/(p-1)$, let $F_{n,m}(\ell)$ be the probability of any failure through entry $\ell$.

$$
F_{n,m}(\ell)\le 2\ell\,\exp(2q\ell/N)
  \left(\frac{1+1/(p-1)}{m+1}\right)^{1/p}.
$$

[`S.bound`](../../ParticleSharedBound.lean) uses two estimates.

* A parent satisfies $z(x)\le a$. Bound the charge by $h_m(Q_w\{z<z(x)\})$ and average over $D_x$. Under $x\sim Q_w$ the inner mass is uniform. [Jensen and the scalar integral](../../ParticleSharedBudget.lean) bound the $p$th power of the resulting function in prior mean by $(1+1/(p-1))/(m+1)$.
* A selected parent need not have the prior law. For a bounded nonnegative test, take the largest conditional average over rational strict prefixes containing the seed, including the seed value as fallback. [Weak type $(1,1)$](../../ParticleSectionMax.lean) and [integration over levels](../../ParticleSectionMaxLp.lean) give $L^p$ norm at most $q$ times the test norm. The [averaged operator](../../ParticleSectionMaxMix.lean) controls the exact and finite steps, including boundary seeds under the conditional no-atom hypothesis. [Iterating over the live sum](../../ParticleSectionMaxHistory.lean) pays for actual parent selection. This avoids the [global linear envelope obstruction](../../ParticlePoolObstruction.lean).

For a fixed exponent, `Shared.fast_powerPool` gives $\lceil N^{d+1+\varepsilon}\rceil$ for any $\varepsilon>0$. A smaller choice uses [varying conjugates](../../ParticleSharedSlow.lean) with $q=2+\sqrt{\log N}$. On a fixed horizon $H\ge0$, choosing $A=2(d+3+2H)$ in the table's bound gives
$$
N^d F_{n,m}(\lfloor NH\rfloor)\le
2H e^{4H+1}e^{-\sqrt{\log N}}.
$$
[`Shared.subpowerPool`](../../ParticleSharedSubpower.lean) takes $\lfloor N^{d+1}\exp((\log N)^{3/4})\rfloor$. This works simultaneously for every fixed horizon and eventually lies below every $N^{d+1+\varepsilon}$. The proof does not reach $N^{d+1}\log N$ in the absence of extra section control.

**Historical shells.** For a uniform marginal rank and a birth satisfying `Growing.BirthBound`, count the deleted and live records at rank $a$ through entry $j$, with multiplicity. [`Growing.historical_shell_confidence`](../../ParticleSectionMaxShell.lean) bounds the probability that **any** $j\le k$ and **any** rank reach
$$
(1+4/(N-1))^k\left(2+\log(N^2+1)+t\right)
$$
by $e^{-t}$. The proof bins ranks, controls exponential moments and counts every copy. [The birth test](../../ParticleSectionMaxShell.lean) allows exact sections and finite pools under the same envelope.

## Uncapped stops and direct observations

Suppose $0\le L\le B$ and $L\ge b>0$ on $\{z<c\}$. Require at every seed $x$ that
$$
\int Q_w\{z<c\}\,D_x(dw)\ \ge r>0.
$$
[The waiting bound](../../ParticleSharedWait.lean) gives probability at most $\exp(N-rk/2)$ of no deletion below $c$ in the first $k$ events. For a positive finite pool replace $r$ by $mr/(m+1)$. After such a deletion, the cuts are nonincreasing and the remaining weights telescope. The [deadline](../../ParticleSharedDeadline.lean)
$$
H_\delta=4/r+3+\log(1+B/(\delta b))
$$
has miss probability at most $e^{-N}$. For the exact versus finite coupling, [`S.simultaneous_exp`](../../ParticleSharedFinite.lean) bounds the probability of a miss or disagreement through a hit at **any** tolerance at least $\delta$ by $e^{-N}$ plus the prefix bound at $\lfloor NH_\delta\rfloor$. This is a finite-row statement. The floor may vary with the row. For a shrinking floor, check the resulting growing horizon before taking any limit.

The [fixed-row hitting result](../../ParticleSharedDriftEndpoint.lean) also has almost-everywhere versions for positive scores ordered ahead of zero scores. For the actual carried rank use `Shared.score_reaches` or `Shared.score_auxiliary_reaches`. The bound $(N+1)/r$ concerns the wait for a first positive deletion. The subsequent hit is finite almost surely at every positive tolerance. With a finite pool use the reduced rate above.

[`S.Tracks`](../../ParticleSharedReadout.lean) puts one bound on the difference of the two direct probabilities for **every** measurable event determined by the stopped history. `h.readout (Y := Y) hL` accepts any measurable readout of that prefix, including the index and multiple marks. It allows the event to change with $n$.

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Shared

example {δ : ℝ} (hδ : 0 < δ) :
    Shared.Square.implementation.Tracks true Shared.Square.prior (subpowerPool true)
      (fun x => if Pool.Square.rank x < 1/2 then 1 else 0) δ :=
  Shared.Square.subpower true hδ
~~~

On the [folded square](../../ParticleSharedSquare.lean) the coin chooses a full redraw or the line through the parent with fixed first coordinate $t$. At the half cut the line has passing mass $t$ and the full square has mass $1/2$. The average is at least $1/4$ at every seed. Sections with mass strictly between zero and $\varepsilon$ have auxiliary probability at least $\min(\varepsilon,1)/2$.

There is [a concrete obstruction to uniform one-step approximation](../../ParticleSharedSquareGap.lean). Fix $m$ and let $u=1/(4(m+1))$. The rectangle $(u,2u)\times(0,u)$ has prior mass $1/[16(m+1)^2]$ and lies strictly inside the half cut. At each seed $x$ there, both sections are positive. The exact law returns to $x$ with probability zero, whereas the finite pool returns with probability greater than $1/4$. The test is the singleton of the current seed. The average reciprocal mass is $1+1/(2x_1)>m$. The rectangle shrinks with $m$, so this is compatible with convergence along the selected history.

The example gives an unconditional stopped comparison. [Direct concentration and stopping](section-laws.md#folded-square) now identify the crossing and prove consistency of the exact and growing-pool reports. For a general joint disintegration, `S.section_laws` uses the score support condition and atomless conditional ranks in place of the lower bound on the average passing mass. For this square and general shared sections, [the joint law and actual moments](section-gaussian-lean.md#strict-searches-and-growing-pools) transfer to both strict searches. Use [`tracks.joint_reports S stop q`](../../ParticleSectionJointPool.lean) with $d=0$ for weak limits. With $d=1$, [`tracks.joint_moments S stop h0 q r`](../../ParticleSectionMeanSquarePool.lean) also gives scaled bias and covariance. The [general comparison](../../ParticleSharedSubpower.lean) still accepts other proved exact inference laws. Live marks still require their own shell regularity.

## Checks

Run `lake env lean research/particle-landscape/GrowingPoolTargets.lean` for the public contracts and `python3 -B research/particle-landscape/check_growing.py` for 7,322 rational checks of voting, shared sections and labelled histories. [Full recheck](next-session.md#recheck-from-the-project-root)
