# Exact conditional redraws at the victim rank

[Public contracts](SliceTargets.lean) · [Examples](CheckExtensions.lean#L4458) · [Finite pools](pool-laws.md) · [Next proof](next-session.md)

Draw a point from the prior conditioned on **strictly smaller rank** than the point being deleted. At a cut of positive mass, the full redraw is independent of the chosen parent given the cut. A second version keeps a finite coordinate of the parent and conditions within that section. The [kernel](../../ParticleSliceSampler.lean) holds the seed on a null section.

Two different results apply. For a fixed positive tolerance the completed total and posterior contrast have Gaussian limits, with actual scaled bias and variance limits. At **each fixed population size** the sampler also stops almost surely for every positive tolerance on a single event of probability one. The quantitative waiting bound below is for the first positive deletion. It does not bound the mean time to the final hit.

## Choosing an entry point

Take a standard Borel probability prior $\pi$. A fixed positive-mass truncation can already be part of $\pi$. The likelihood $L$ is measurable, bounded and nonnegative, with $q=\pi(L>0)>0$. The physical coordinates need no moments. The score may have atoms, including an atom at zero.

| Setting | Lean entry point |
|---|---|
| Full redraw with score atoms | [`Slice.score`](../../ParticleSlicePrior.lean), with the tie uniform in the state |
| Atomless score | [`Slice.atomless`](../../ParticleSlicePrior.lean) or `TwinPeaks.slice` |
| Given uniform rank $z$ with $\{L>0\}=\{z<q\}$ almost surely | [`Slice.ranked`](../../ParticleSliceEndpoint.lean) |
| Your own jointly measurable draw on a fixed noise law | [`Slice.implemented`](../../ParticleSliceEndpoint.lean), with the pushforward verified when $z(x)\le a$ |
| Exact redraw retaining a finite flag | [`Slice.retained`](../../ParticleSliceRetained.lean) for the sampler, [`Slice.implemented_retained`](../../ParticleSliceEndpoint.lean) for the combined laws |
| A more general update with a finite representation above every positive floor | [`Slice.Representable.inference`](../../ParticleSliceInference.lean) for asymptotic inference |
| First positive deletion under independent full-prior finite pools | [`Slice.pool_score_reaches`](../../ParticleSliceFinite.lean) with [`Pool.score`](../../ParticlePoolPrior.lean) |

The full-prior result gives a single measurable sampler before the tolerance and marks are chosen. Its noise is one fresh uniform per event, in addition to the order and parent slot. The existence proof uses a standard Borel sampling theorem. An implementation can use a different source of randomness. The law must hold at **every** eligible seed, including those tied with the victim.

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory
example {X : Type} [MeasurableSpace X] [StandardBorelSpace X] (π : Measure X)
    [IsProbabilityMeasure π] {L u : X → ℝ} {δ : ℝ} (hδ : 0 < δ)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < (π {x | 0 < L x}).toReal)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    let w := RandomRank.rank π L
    ∃ F t, Pool.DirectStop (π.prod unitDraw) unitDraw w F (L ∘ Prod.fst) δ t ∧
      ∃ V W, 0 ≤ V ∧ 0 ≤ W ∧
        Pool.DirectReports (π.prod unitDraw) unitDraw w F (L ∘ Prod.fst) (u ∘ Prod.fst)
          δ t (∫ x, u x ∂π) ((∫ x, L x * u x ∂π) / (∫ x, L x ∂π)) V W := by
  obtain ⟨F,_,_,h⟩ := Slice.score π hL h0 hb ha
  obtain ⟨t,stop,reports⟩ := h.physical hδ
  exact ⟨F,t,stop,reports hu bu⟩
~~~

For the second example the conditional mass at rank $1/2$ is $3/4$ on flag zero and $1/4$ on flag one. In both cases the mass stays positive at every positive cut. The same update admits both a finite-row bound and inference at every fixed positive tolerance.

~~~lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ParticleReview.Slice
example (n : ℕ) :
    ∃ F, Inference (Example.ν.prod unitDraw) unitDraw Example.z F Example.score ∧
      (∑' k, waiting (Example.ν.prod unitDraw) unitDraw Example.z Example.score F n k)
        ≤ 4 * (population n + 1) := by
  obtain ⟨F,_,_,_,h⟩ := Example.fixed_rows
  exact ⟨F,h.toInference,(h.bound n).trans_eq (by ring)⟩
~~~

## A finite representation above each positive floor

The actual redraw needs no preliminary choice of floor or horizon. For the proof, consider the closed band $c\le a\le 2c$ for $0<c\le1/2$, with $z$ uniform under $\pi$. The cells $C=\{z<c\}$ and $U=\{c\le z\le 2c\}$ both have mass $c$. Write $d=\pi(z<a\mid U)$ and $p=1/(1+d)$. The [exchange](../../ParticleSliceCells.lean) proposes an independent conditional draw from the opposite cell, holding outside both. The inner move redraws within $C$ and holds elsewhere. Both proposals are [prior-reversible](../../ParticleSliceExchange.lean).

Run [three attempts](../../ParticleSliceThree.lean) in this order. At each attempt accept a proposed destination only if its rank is strictly below $a$.

1. Exchange the cells.
2. Redraw within the lower cell.
3. Exchange the cells with probability $p$, holding otherwise.

An upper seed, including one at $a$, enters $C$ at the first attempt. It finishes in the passing part of $U$ with probability $pd$. A lower seed reaches that passing part initially with probability $d$. Its final upper probability is
\[
d(1-p)+(1-d)pd=pd.
\]
The conditional draws remove any dependence on the seed. When $d=0$ the result is the lower conditional law. The formal proof compares bounded tests without dividing by $d$. [Invariance](../../ParticleSliceValue.lean) identifies their constant value with the mean under $\pi(\,\cdot\mid z<a)$.

Concatenating bands gives **one list of $3(k+1)$ attempts** for all $2^{-(k+1)}\le a\le1$. Each stage has a fixed proposal and a continuous probability function of the cut. Earlier stages preserve eligibility and later ones preserve the exact strict prior. The list length can increase when the floor decreases. This leaves the [global envelope obstruction](../../ParticlePoolObstruction.lean) intact.

## The history and the stopping rule

At entry $j$ the cloud has undergone $j$ replacements. The fresh order chooses a maximal rank for deletion at event $j+1$. All other labels survive, including tied labels. The stage probabilities are frozen before drawing the parent. The [clock reference](../../ParticleSliceReports.lean) evaluates those probabilities at $\exp(-j/N)$ and still runs each strict destination test at its own realised cut.

For each fixed $H\ge0$ and $0<c<\exp(-H)$ [`Inference.escape`](../../ParticleSliceInference.lean) gives
\[
 N^p\,\Pr\{\exists j\le\lfloor NH\rfloor:\ a_j\notin[c,1]\}\longrightarrow0
 \qquad(p=0,1,2,\ldots).
\]
The [proof simulator](../../ParticleSlicePatch.lean) uses the direct sampler on eligible seeds inside the band. Outside it, one uniform implements the entire staged walk. Its birth law matches the staged law at every input. This supplies the escape estimate from the [finite family bounds](../../ParticleSliceFamily.lean) and the existing rank control before transferring it to the direct history. The [prefix comparison](../../ParticleSliceLocal.lean) includes the deletion orders and parent slots.

Fix $\delta>0$. The unique positive crossing $t$ solves
\[
 (1+\delta)\int_{\{z<e^{-t}\}} L\,d\pi=\delta\int L\,d\pi.
\]
Choose $H>t$ and then a floor below $e^{-H}$. The probability of missing a strict post-replacement hit through $\lfloor NH\rfloor$ is also $o(N^{-p})$ for every fixed natural $p$. On the remaining common streams the two histories agree through a hit. This suffices for the uncapped report and all deadline reports. For actual scaled second moments the [transfer](../../ParticleSliceTransfer.lean) needs only $o(1/N)$ exceptional probability because the unscaled reports are bounded.

Use `h.comparison hδ` to expose the crossing, stop and comparison for any such $H$. The reference for that horizon works for every fixed bounded measurable mark $u$. The centres are $\pi u$ and $\pi(Lu)/\pi L$. Each centred report on the $\sqrt N$ scale has vanishing bias and actual variance converging to its own reference variance. The Gaussian law may be degenerate. The theorem supplies existence of these variances and no fitted standard error. A finite deadline eventually beyond $t$ by a fixed positive margin gives the same limits. A miss uses index zero and a zero posterior denominator gives zero. The result gives no joint limit across marks or stopping-time fluctuation law. Live marks still require separate shell regularity.

## Retaining a finite coordinate

Under $\nu\otimes\pi$ on $\mathrm{Fin}(r)\times X$, assume every flag has positive mass and the marginal rank is uniform. The conditional CDF $Q_i(a)=\pi\{y:z(i,y)<a\}$ must be positive for every $a>0$. It may have flat intervals. At a fixed marginal floor $c$ build the list on each section at floor $Q_i(c)$. [The CDF transform](../../ParticleSliceQuantile.lean) sends the rank on that section to a uniform. For each fixed $a$ the strict tests agree almost surely on fresh proposals. A [separate argument](../../ParticleSliceWarp.lean) handles proposals equal to the seed, where the two decisions give the same location. This proves the law at every eligible seed before evaluating at a random cut. The [combined list](../../ParticleSliceFlag.lean) acts only on the retained flag.

In the [two-flag example](../../ParticleSliceExample.lean) a fair flag chooses between $y$ and $1-y$ in an order depending on $y$. The two conditional CDFs are constant on $[1/2,3/4]$ and $[1/4,1/2]$ respectively. The score is the indicator of rank below $1/2$. The bound $4(N+1)$ uses the smaller conditional positive mass.

## First positive deletion at fixed population

Let $T$ count replacements through the first deletion of a strictly positive score, with $N=n+2$. Before this happens count the positive labels. At that deletion set the count permanently to $N+1$. If a nonpositive deletion gives a positive birth with conditional probability at least $b>0$, the [expected increment](../../ParticleSliceWait.lean) before payment is at least $b$ for $b\le1$. Telescoping the bounded count gives
\[
 \sum_{k\ge0}\Pr(T>k)\le (N+1)/b.
\]

| Update | Valid $b$ |
|---|---|
| Full exact redraw | $q$ |
| Exact redraw within the retained flag | $\min_i Q_i(q)$ |
| Full pool with $m\ge1$ independent candidates | $mq/(m+1)$ |

For the [finite pool](../../ParticleSliceFinite.lean) a nonpositive victim has rank at least $q$ on a conull invariant set. Each fresh positive candidate passes almost surely and receives weight at least $1/(m+1)$. For all three updates, after one positive deletion the dead evidence is bounded away from zero on that stream and the remaining weighted live score tends to zero. Hence [one event per row](../../ParticleSliceAlmost.lean) gives a finite strict hit simultaneously for every $\delta>0$. This leaves exceptional streams possible.

The [binary comparison](../../ParticleSlicePlateau.lean) uses the same prior, score and ranking for three updates. Both full redraws hit almost surely. If the finite pool keeps the binary score flag and redraws just the second coordinate and tie uniform, an all-zero initial cloud stays there and the miss probability is at least $2^{-N}$. The positive-section hypothesis excludes that example from the exact retained-coordinate result.

The [growing pool results](growing-laws.md) now cover a shared random auxiliary, comparison with arbitrarily small sections and stopped inference whenever an exact reference law is available. The [exact rational checks](check_extension_review.py) exercise the band identity, composition, conditioning and finite-pool drift. They are independent finite tests.
