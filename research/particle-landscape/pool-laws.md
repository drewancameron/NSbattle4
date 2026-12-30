# Cut-dependent finite conditional pools

[Public proofs](PoolTargets.lean) · [Examples](CheckExtensions.lean#L4359) · [Kernel programme](extension-review.md#a-finite-bridge-to-genuine-slice-moves) · [Next proof](next-session.md)

At a death, give the surviving parent one vote. Draw $m$ fresh candidates and give each one vote if its rank is strictly smaller than the victim's. Choose a vote uniformly. Two identical passing candidates get two votes. The seed keeps its vote even on the boundary.

**Stopped inference** holds for each fixed $m>0$ on the full prior, on a product with a retained finite coordinate, and on a square with a continuum of different section laws. The common condition is a [representation by strict attempts](../../ParticlePoolRepresentation.lean) on stable sections. **One-step results** allow the section itself to be chosen at random given the parent. They also cover exact conditional redraws and give estimates uniform in $m$.

**Follow-up.** [Exact redraws](slice-laws.md) now have stopped reports under full redrawing and within finite retained flags with positive conditional mass below every positive cut. [Full independent pools](../../ParticleSliceFinite.lean) also hit almost surely on each fixed row. The [binary comparison](../../ParticleSlicePlateau.lean) isolates the effect of retaining a score flag.

## Public calls

Use a standard Borel probability prior $\pi$ and a bounded measurable nonnegative likelihood $L$ with $\pi(L>0)>0$. Fixed truncation can be incorporated directly in $\pi$. With atoms, carry a tie uniform as part of the state. Draw a fresh tie for each candidate and keep the old pair intact if the seed vote wins. This is the full-prior algorithm, with no pilot or restart.

| Application | Entry point |
|---|---|
| Full independent candidates and atomless score | [Pool.atomless](../../ParticlePoolPrior.lean) |
| Full independent candidates and carried ties | [Pool.score](../../ParticlePoolPrior.lean) followed by [physical](../../ParticlePoolPhysical.lean) |
| Retain $i$ in $\nu\otimes\mu$ on $\mathrm{Fin}(r)\times X$ with $\nu\{i\}>0$ for all $i$ | [Pool.product_atomless or Pool.product_score](../../ParticlePoolEndpoint.lean) |
| Retain a real coordinate on the uniform square | [Pool.Square.stopped](../../ParticlePoolEndpoint.lean) |
| Two peaks on a one-dimensional prior | [TwinPeaks.pool](../../ParticlePoolEndpoint.lean) |
| Custom uniform rank, positive support a strict rank cut almost surely | [Pool.ranked](../../ParticlePoolPrior.lean) with a prior-reversible redraw and a representation |

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory
example {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {L u : X → ℝ} {m : ℕ} {δ : ℝ}
    (hm : 0 < m) (hδ : 0 < δ) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) (ha : 0 < (π {x | 0 < L x}).toReal)
    (hu : Measurable u) (bu : ∃ B : ℝ, ∀ x, |u x| ≤ B) :
    let z := RandomRank.rank π L
    let ρ := π.prod unitDraw
    ∃ t > 0, ∃ V W, Pool.DirectReports ρ (Pool.blockLaw ρ m) z
      (Pool.sample m z (fun _ => id)) (L ∘ Prod.fst) (u ∘ Prod.fst) δ t
      (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨t,stop,reports⟩ := (Pool.score π hm hL h0 hb ha).physical hδ
  obtain ⟨V,W,_,_,hr⟩ := reports hu bu
  exact ⟨t,stop.positive,V,W,hr⟩
~~~

For $N=n+2$, [the history](../../ParticlePoolHistory.lean) at $k$ records all labelled particles after $k$ replacements, the fresh deletion order and the surviving parent slot for event $k+1$. Delete just one maximal rank. All other ties survive. The selected vote is the birth. [History.index](../../ParticleLocationRead.lean) takes the first $k\ge1$ where the remaining weighted live mean of $L$ is strictly below $\delta$ times the accumulated dead sum of $L$. A miss gives index zero. The finite search includes the deadline and uses that deadline on a miss. A zero denominator gives posterior value zero.

[DirectStop](../../ParticlePoolReports.lean) gives one positive fluid crossing $t$ with strict signs on either side, measurability, vanishing miss probability and convergence of the index divided by $N$ to $t$. For each bounded measurable $u$ the two [reports](../../ParticleMixRare.lean) have centres $\pi u$ and $\pi(Lu)/\pi L$. Use $u=L$ in the first for evidence. Each has a centred Gaussian limit on the $\sqrt N$ scale, vanishing scaled bias and $N$ times actual variance tending to the corresponding variance. These variances may be zero. The same pair works for finite deadlines eventually beyond $t$ by a fixed positive margin and for the clock reference below. These are marginal results. No joint coupling of the reported errors or fitted standard errors is asserted.

## Why the stopped result works

Write $A_a=\{z<a\}$. Fix any candidate law $R_x$ at a seed $x$ and set $q=R_x(A_a)$. Averaging the [uniform index draw](../../ParticlePoolDraw.lean) gives the [exact formula](../../ParticlePoolFormula.lean)
$$
 P_{m,a}f(x)=h_m(q)f(x)+r_m(q)\int_{A_a} f\,dR_x,\qquad
 h_m(q)=\frac{\sum_{i=0}^m(1-q)^i}{m+1},\quad
 r_m(q)=\frac{\sum_{i=0}^m\sum_{j<i}(1-q)^j}{m+1}.
$$
Here $h_m+qr_m=1$. The first coefficient counts selection of the seed index. With atoms a fresh vote may also return the seed location. In particular $q=0$ causes no division by zero.

The [direct sampler](../../ParticlePoolSampling.lean) needs no conditional mass calculation. To represent the update by repeated attempts, assume $R_y=R_x$ for $R_x$-almost every $y$, for **every** $x$. For the proof choose a coin with $(1-pq)^m=h_m(q)$. The [continuous formula](../../ParticlePoolWeight.lean) uses $p=r_m(q)/\sum_{j<m}h_m(q)^{j/m}$ on $[0,1]$. At each of $m$ independent attempts, use the coin to choose redraw or identity, then test the destination against the same strict cut. Stability keeps the law of every redraw unchanged. The [final state law](../../ParticlePoolWalk.lean) agrees at every cut and seed, including a tied seed. The [labelled histories](PoolTargets.lean#L74) therefore agree in law at every population size. The candidate lists and internal attempt logs are outside this comparison.

Two constructions supply the parameter family for that proof.

* [Finite section types](../../ParticlePoolFibres.lean) use a finite vector of continuous conditional mass functions. For [products](../../ParticlePoolProduct.lean) absolute continuity of each positive slice relative to the full prior gives continuity from uniformity of the marginal rank.
* [Regular sections](../../ParticlePoolRegular.lean) allow infinitely many conditional rank laws. Assume a common Lipschitz constant in the cut and ranks in $[0,1)$ almost surely under every redraw. One clamped cut parameter suffices. A symmetric gate takes the smaller of the two endpoint coins. Along the actual redraw the endpoint coins agree.

At event $k+1$, freeze the parameter at the victim rank before the parent draw. The [cut estimate](../../ParticlePoolTracking.lean) uses the walk covering and positive envelope before tracking is known. [Vector tracking](../../ParticlePoolVector.lean) compares the fitted parameter with the one at $\exp(-k/N)$. The reference still tests destinations at **its own actual victim rank**. This distinction is essential to the shared variances. The proof never treats the surviving labels as conditionally iid.

## Four checks on the law

**1.** [Changing the cut](../../ParticlePoolSeparation.lean) changes a probability even on a set contained in both cuts. With a uniform prior, identity rank, seed $1/3$ and two candidates, the probability of landing below $1/4$ is $5/24$ at cut $1/2$ and $3/16$ at $3/4$. One fixed proposal followed by one strict destination test cannot do this. The argument leaves open representations by whole schedules.

**2.** On the [folded square](../../ParticlePoolSquare.lean) retain $x$ and redraw $y$ uniformly. For $0<y<1$ use $\min(y,1-y)$ when $y<x$, $\max(y,1-y)$ when $x<y$, and $y$ on the diagonal. Use zero outside this interval. The marginal rank is uniform and each conditional distribution function is 2-Lipschitz. At cut $1/2$ the passing probability is exactly $x$. It almost surely avoids any prescribed countable list. There is no finite list of section mass functions for this redraw. The score is one minus the rank.

**3.** [Two peaks](../../ParticlePoolPeaks.lean) test both sides of the [split at $7/2$](../../ParticleTwinPeaksSaddle.lean). From the left maximum $1/4$ with two independent candidates, entry into $(5/8,7/8)$ increases strictly on score thresholds $[3,4]$, decreases strictly on $[4,5]$ and vanishes from $5$ onwards. This measures one transition from a specified seed. Survival of a mode over the run is a separate question.

| Score threshold | $13/4$ | $7/2$ | $4$ | $9/2$ | $5$ |
|---|---:|---:|---:|---:|---:|
| Two-peak entry probability | $65/384$ | $11/64$ | $3/16$ | $5/48$ | $0$ |

**4.** On the [binary plateau](../../ParticlePoolPlateau.lean) a retained fair flag sets the score to zero or one. An all-zero initial cloud has probability $2^{-N}$ and then the stopping gap stays zero on every stream. Thus misses have positive probability for every finite $N$ while the probability tends to zero.

## Random sections and exact redraws

Allow $\pi(dx)D(x,dw)=\nu(dw)Q_w(dx)$. Draw [one common auxiliary](../../ParticlePoolAuxiliary.lean) from $D_x$, then draw all $m$ candidates independently from $Q_w$. Write $R=DQ$. [Swapping](../../ParticlePoolBalance.lean) the seed with the selected index preserves the iid section law and the vote count when both pass. This gives [detailed balance](../../ParticlePoolConditional.lean) on the strict cut. Also $\pi R=\pi$ and $P_{m,a}f\le f+mRf$ for bounded nonnegative $f$. The [ordered product](../../ParticlePoolEnvelope.lean) of these positive bounds has prior cost $\prod_j(1+m_j)$.

For the [exact move](../../ParticlePoolLimit.lean) $P_{\infty,a}$, draw from the normalised restriction of $Q_w$ to $A_a$ when the mass is positive and hold at the seed otherwise. [Balance and invariance](../../ParticlePoolExact.lean) hold on the strict cut for the general disintegration.

For $a\le b$ and $|f|\le B$, coupling the same candidates and uniform costs at most $2BmR(x,A_b\setminus A_a)$ at every seed. When the seed is integrated against the **unnormalised** smaller strict prior there is a [stronger result](../../ParticlePoolControl.lean). For every finite pool and the exact section redraw $P_{\infty,a}$,
$$
 \int_{A_a}|P_{m,b}f-P_{m,a}f|\,d\pi
 \le 2B\,\pi(A_b\setminus A_a) \le 2B(b-a)
$$
where only the last inequality uses a uniform rank. In a section with masses $p\le q$, the [decrease in the old votes](../../ParticlePoolUniform.lean) equals $r_m(q)(q-p)$. Integration supplies the factor $p$, and $p\,r_m(q)\le1$. This explains why the constant can be independent of $m$. The integral excludes boundary seeds. Copies can put a tied survivor at the realised boundary with positive probability even when every deterministic rank level is prior-null. A selected history therefore needs its own control.

For **product sections**, retain $w$ and redraw the second coordinate. The [measurable Gibbs kernel](../../ParticlePoolGibbs.lean) holds on a null section. The [total variation bound](../../ParticlePoolSection.lean) for the two conditional laws is $1-p/q$ for $q>0$ and zero otherwise. The smaller cut attains it when $p>0$.

For **any disintegration**, write $M_{w,a}f(x)$ for the exact conditional mean with seed fallback. Before averaging over $w$, the [signed one-step error](../../ParticlePoolLimit.lean) is $h_m(p)\big(f(x)-M_{w,a}f(x)\big)$. Since $p h_m(p)\le1/(m+1)$,
$$
 \int_{A_a}|P_{m,a}f-P_{\infty,a}f|\,d\pi\le \frac{2B}{m+1}.
$$

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory
example {X W : Type} [MeasurableSpace X] [MeasurableSpace W]
    {π : Measure X} {ν : Measure W} [IsProbabilityMeasure π] [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    (h : (π ⊗ₘ D).map Prod.swap = ν ⊗ₘ Q) {z f : X → ℝ} {a b B : ℝ}
    (hz : Measurable z) (hu : π.map z = unitDraw)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ B) (hab : a ≤ b) (m : ℕ) :
    (∫ x in {x | z x < a}, |Pool.step D Q m z b f x - Pool.step D Q m z a f x| ∂π)
      ≤ 2 * B * (b-a) :=
  (Pool.common_variation h hz hu hf hb hab).2 m
~~~

## Where the history bound fails

If each positive section mass is at least $c>0$ for $D_x$-almost every section at each seed and cut under study, [one envelope](../../ParticlePoolLocal.lean) works for every $m$ and exact redraws. For bounded $f\ge0$ it is $f+Rf/c$, with prior integral $(1+1/c)\pi f$. Null sections are allowed.

[The obstruction](../../ParticlePoolObstruction.lean) already occurs on the uniform interval. Take $f=1_{(0,t)}$ and, for $t<x<1/2$, choose $a=2x$. The exact redraw has mean $t/(2x)$. A sufficiently large finite pool still gives at least $t/(4x)$. Any single positive envelope valid at all interior seeds and all cuts must therefore cost at least $t\log(1/(2t))/4$. Its ratio to $\pi f=t$ is unbounded as $t$ decreases. Even allowing a different envelope for each $m$ cannot give a common linear cost constant.

[Fixed-horizon localisation](slice-laws.md#the-history-and-the-stopping-rule) controls the realised cut for locally representable updates. A lower bound on the marginal cut alone allows tiny conditional sections. The [growing pool proof](growing-laws.md) uses maximal conditional averages to control the selected history, including shared random sections with atomless conditional ranks. This gives a stopped comparison and transfers inference from a proved exact law. Live marks also retain their separate shell-mean regularity requirement.
