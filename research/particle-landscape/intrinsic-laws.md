# Adaptive refreshment on a heavy-tailed product

[Lean contracts](IntrinsicTargets.lean) · [Examples](CheckExtensions.lean#L5107) · [Mixture framework](mix-laws.md) · [Exact checks](check_intrinsic.py)

There are two distinct inference problems on the same prior. Write $x=\max(0,x_1)$, draw the first coordinate from the Lomax law $\Pr(x>b)=1/(1+b)$ for $b\ge0$, and independently draw $y\sim\nu$ on a standard Borel space. Define $q=1/(1+x)$. Both scores are uniform on $(0,1)$ under this prior $\pi$, and both have evidence $1/2$. Their [upper ranks](../../ParticleIntrinsicRank.lean) are exact even at exceptional seeds.

| Physical score $L$ | Rank $z$ fitted on survivors | Strict cut $z<a$, with $0<a<1$ | Position under the posterior |
|---|---|---|---|
| `up`, $1-q$ | `down`, $q$ | $x>1/a-1$ | Infinite mean |
| `down`, $q$ | `up`, $1-q$ | $x<a/(1-a)$ | Mean one, infinite second moment |

The [tail argument](../../ParticleIntrinsicTail.lean) uses the lower bound $b\Pr(x>b)=b/(1+b)$ on the first moment above $b$. On every fixed positive cut of the increasing score, that tail moment would tend to zero if the position were integrable. The same cut also has infinite second moment. For the decreasing score, $qx=1-q$, while $qx^2=(1-q)x\ge x-1$. The [weighted integrals and divergence proof](../../ParticleIntrinsicReports.lean#L64) therefore give both posterior conclusions. The second moment here concerns a draw from the posterior. The sampling variance of a posterior **estimate** is a separate quantity.

## A labelled birth

At event $k+1$ there are $N=n+2$ labels. A fresh order selects one label of largest rank $a$. Its $N-1$ survivors include any other tied labels. Set $p$ to their mean rank, then draw a uniform surviving label. The [fit](../../ParticleIntrinsicClock.lean) is the survivor average of the rank itself, a bounded intrinsic coordinate computed from the physical position. The physical proposals use the prior itself.

On each of $m>0$ attempts redraw the radial coordinate. With probability $p$ redraw the whole second coordinate independently as well. Keep the current pair if the proposed rank is at least $a$. Freeze $a,p$ for the event and draw a fresh coin on each attempt. [Both branches](../../ParticleIntrinsicRefresh.lean) are reversible for the product prior. [The exact conditional walk](../../ParticleIntrinsicWalk.lean) identifies the pushforward of the native proposal block with the $m$-th power of this strict kernel even on boundary seeds. The weight affects refreshment of $y$. Both branches propose the same radial law. The position report tests the ratio argument. The bright-ray and sign-pattern reports involve the coordinate whose refreshment depends on the fit.

For any measurable $B$, let $b$ be the fraction of surviving **labels** with $y\in B$. At each attempt a passing full redraw has probability $pa$. All other outcomes retain the second coordinate. Iterating the affine update and [averaging over parents](../../ParticleIntrinsicBirth.lean) gives
$$
 \Pr(y_{\rm birth}\in B\mid X,o)
 =\nu(B)+(1-pa)^m[b-\nu(B)].
$$
Here $X$ is the cloud before deletion and $o$ the fresh order. This is the chance the final birth belongs to $B$, even if several attempts pass.

### A missing ray

Take the [fair sign law](../../ParticleIntrinsicRays.lean) at $-1,+1$. The two rays $[0,\infty)\times\{-1,1\}$ have prior mass one and planar area zero. An attempted walk from the rays stays on them almost surely. Under the increasing score, both $p$ and $a$ are positive on every cloud. With all survivors on the negative ray, the [positive-ray birth probability](../../ParticleIntrinsicReentry.lean) is
$$
 \tfrac12[1-(1-pa)^m]>0.
$$
For example, if $a=1/2$, $p=1/4$ and $m=2$, the probability is $15/128$.

There is no positive essential lower bound, even at the first deletion for fixed $N,m$. For any $\epsilon>0$, choose $b_0=m/\epsilon$. The [event](../../ParticleIntrinsicRare.lean) that all initial signs are negative and all radii exceed $b_0$ has probability $[1/(2(1+b_0))]^N$. For every order, $a\le1/(1+b_0)$, so the birth probability is at most $m/[2(1+b_0)]<\epsilon$. This proves a one-event statement. Survival over a run and the wait for a return require further arguments.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Menu ParticleReview.Intrinsic
variable {m n : ℕ} {hm : 0 < m}

example (D : Run coin down hm) (X : Label n → ℝ × ℝ) (o : OrderCode n)
    (h : ∀ i : Fin (n+1), (X ((victimRank down X o).succAbove i)).2 ≠ 1) :
    0 < fittedBirth D 0 X o {1} := (bright_reentry D 0 X o h).2
```

### A function-valued state

The [sequence example](../../ParticleIntrinsicSequence.lean) takes $y:\mathbb N\to\mathbb R$ with independent fair signs. A full redraw replaces the entire sequence. For a prescribed sign pattern on a finite index set $S$, the cylinder has prior and increasing-score posterior mass $2^{-|S|}$. If every survivor misses it, the reentry probability is $2^{-|S|}[1-(1-pa)^m]$. The [public report contract](IntrinsicTargets.lean#L88) checks a completed total and posterior for each fixed cylinder, including finite searches. The infinite product describes a probability law, with no claim of a finite algorithm that writes every coordinate.

## Fit and strict crossing

On the strict fluid cut $z<r(t)=e^{-t}$, the conditional rank mean is $r(t)/2$ for $t\ge0$. This is the [deterministic reference](../../ParticleIntrinsicClock.lean) at time $t=k/N$. Both physical rules use the exact widths $r((j-1)/N)-r(j/N)$ for deleted marks and add the post-replacement live mean times $r(k/N)$. Denote that completed total by $T_k(f)$. The first search reads $k\ge1$ and requires the live score remainder to be strictly smaller than $\delta$ times the accumulated dead score. Equality continues. A miss gives index zero. A finite search forces the deadline index $\lfloor N H_N\rfloor$ on a miss. The posterior $T_k(Lu)/T_k(L)$ is zero at a zero denominator.

For either score, the fluid live score mass at remaining mass $a$ is $\int_0^a(1-z)\,dz=a-a^2/2$. The unique zero of the gap at $t=-\log a$ therefore uses
$$
 \delta=\frac{a(2-a)}{(1-a)^2}.
$$
At $a=1/2$ the tolerance is $3$, the crossing time is $\log 2$ and the next fitted weight at the actual first hit converges in probability to $1/4$. [`Chart.next`](../../ParticleIntrinsicSampler.lean) gives $a/2$ for any $0<a<1$.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Intrinsic

example {m : ℕ} (ht : 0 < m) : ∃ D : Run coin down ht,
    D.MixComparison up (increasing coin).fitted (reference (prior coin) down) ∧
    D.MixStopped up (reference (prior coin) down) 3 (Real.log 2) := by
  obtain ⟨D,compare,stops⟩ := sampler coin (increasing coin) ht
  have h := stops (a := 1/2) (by constructor <;> norm_num)
  rw [show tolerance (1/2) = 3 by norm_num [tolerance],one_div,Real.log_inv,neg_neg] at h
  exact ⟨D,compare,h⟩
```

For any positive tolerance use `(increasing ν).reports D hδ hu bu` or `(decreasing ν).reports D hδ hu bu`, with `hu : Measurable u` and `bu : ∃ U : ℝ, ∀ x, |u x| ≤ U`. The lift comes before the tolerance and the mark. Each rule uses its own index. For a total the centre is $\pi u$ and for a posterior it is $\pi(Lu)/\pi L$. [`Mix.Report`](../../ParticleMixRare.lean) at centre $c$ and variance $V$ gives
$$
 \sqrt N(Y_N-c)\Rightarrow\mathcal N(0,V),\qquad
 \sqrt N(\mathbb E Y_N-c)\to0,\qquad N\operatorname{Var}(Y_N)\to V.
$$
The two rules share one variance per report. The limits are marginal. The theorem gives existence of a nonnegative limiting variance. It leaves strict positivity, a variance formula and standard error estimation open. A finite deadline must eventually exceed the crossing by a fixed positive margin.

## The unbounded position estimate

For the decreasing score, $u=x$ has a bounded numerator mark $Lu=1-L$ and centre one. More generally [`weighted_bound`](../../ParticleIntrinsicReports.lean) permits $|u|\le C(1+x)$, including dependence on the second coordinate. The [strongest result for this sampler](../../ParticleIntrinsicUnbounded.lean) gives the original report's scaled bias and variance even at the uncapped search. Several intermediate results apply to the adaptive mixture framework under the following separate hypotheses.

| Estimate and search | Extra hypotheses beyond the stopped mixture theorem | Result |
|---|---|---|
| Original posterior, first strict hit or finite search with margin | $u$ measurable, $\sup|Lu|<\infty$, $Z=\pi L>0$ | [Weak Gaussian limit](../../ParticleIntrinsicRatio.lean) |
| Final posterior clipped to $[-N,N]$, same searches | Same hypotheses | [Weak limit, scaled bias and variance](../../ParticleIntrinsicWeighted.lean) |
| Original posterior, finite search with margin | Additionally $L$ uniform under $\pi$ and eventually $H_N\le j\log N$ for some fixed positive integer $j$ | [Weak limit, scaled bias and variance](../../ParticleIntrinsicRaw.lean) |
| Original posterior, both searches | Bounded weighted mark and an [eventual bound on the denominator’s inverse eighth moment](../../ParticleIntrinsicAny.lean) for every selector and every sequence of measurable indices, with eventual almost-sure positivity | [Weak limit, scaled bias and variance](../../ParticleIntrinsicUnbounded.lean) |

Each result gives one variance across the eligible selectors and searches. The cap affects only the value returned for the posterior. A finite deadline affects when to report. The final row needs no upper deadline. All four rows require bounded $L$ and $Lu$. For the increasing score the [unbounded numerator proof](weighted-laws.md) now gives weak Gaussian limits when $u=x^\gamma g(y)$, $0<\gamma<1/2$ and $|g|\le1$. Unbounded evidence remains open.

### Why the weak law extends

Set $c=\pi(Lu)/Z$ and $g=L(u-c)/Z$. The effective mark $g$ is bounded, has mean zero, and at any positive observed denominator
$$
 \sqrt N\left(\frac{T_J(Lu)}{T_J(L)}-c\right)
 = \sqrt N\,T_J(g)\,\frac{Z}{T_J(L)}.
$$
Use the stopped total theorem twice on the same native row and at the same index. The score total tends to $Z$, so a vanishing-probability event covers a denominator below $Z/2$, including the fallback. Slutsky's theorem gives the law of the original ratio.

### How the moment arguments differ

[All positive integer moments](../../ParticleIntrinsicMoments.lean) of the scaled error of a bounded total are uniformly bounded under either search. At a finite deadline a disagreement with the first hit costs at most a polynomial times the superpolynomial miss probability. These bounds hold for every predictable selector. The weak limit uses tracking of the deterministic reference.

For the clipped ratio, near the true denominator clipping contracts error once $N\ge|c|$. If $|T_J(L)-Z|\ge Z/2$, the crude scaled bound $\sqrt N(N+|c|)$ costs at most a constant times the cube of the scaled denominator error for large $N$. [The fourth moment](../../ParticleIntrinsicFourth.lean) uses numerator order four and denominator orders four and twelve. Consistency makes clipping asymptotically invisible to the weak law. [Uniform integrability](../../ParticleIntrinsicUpgrade.lean) gives the clipped estimator's mean and variance limits.

For the raw ratio, let $I$ be the mean initial score. On **every stream** the [deterministic lower bound](../../ParticleIntrinsicLower.lean) is
$$
 T_k(L)\ \ge\ e^{-k/N}I.
$$
Each deleted original label contributes width at least $e^{-k/N}/N$, since $e^{1/N}-1\ge 1/N$. Each surviving original label contributes that same lower bound on its weight. Scores are nonnegative. At a deadline $H_N\le j\log N$ this gives $I\le N^j T_J(L)$.

For iid uniform scores and $N\ge16$, AM–GM and independence yield the [inverse estimate](../../ParticleIntrinsicInverse.lean)
$$
 \mathbb E[I^{-8}]\le\prod_{i=1}^N\mathbb E[L_i^{-8/N}]
 =(1-8/N)^{-N}\le e^{16}.
$$
With $D=T_J(L)$, $X=\sqrt N\,T_J(L(u-c))$ and $Y=\sqrt N(D-Z)$, [the product bound](../../ParticleIntrinsicProduct.lean) gives
$$
 |X/D|^4\le K(Z,j)(1+|X|^{16}+|Y|^{32j}+I^{-8}).
$$
Indeed $D\ge Z/2$ controls the reciprocal directly. Otherwise $N^j\le(2/Z)^{2j}|Y|^{2j}$, and two applications of the square inequality bound the product. The uniform fourth moment is [eventual](../../ParticleIntrinsicEventual.lean). The moment argument makes no integrability claim on the first few rows.

### Removing the upper deadline for this sampler

The last row of the table uses the first $N$ births even when the reported index is earlier. The proof examines the continuing noise stream. The implementation can stop at its own index. For the decreasing score write $A_i$ for the initial scores and $B_i$ for the birth scores. At **every** completed index $k$,
$
 T_k(L)\ \ge\ e^{-1}\left(\prod_{i=1}^N A_i \prod_{i=1}^N B_i\right)^{1/N}.
$
For $k\le N$, use $T_k(L)\ge e^{-1}I$, AM–GM and $B_i\le1$. For $k\ge N$, the first $N$ deletions each weigh at least $e^{-1}/N$. The product of their scores times the product of the live scores after $N$ events equals the product of the initial and birth scores, since each event replaces one label. Live scores are at most one. Apply AM–GM to the deleted scores. [This pathwise argument](../../ParticleIntrinsicPrefix.lean) allows ties and repeated particles.

Given the cloud, order and chosen parent, the final strict attempt starts at a score at least as high as the deleted score. The final proposal has uniform score under either branch. Acceptance returns that score and rejection returns a score at least as high. For $N\ge16$, the [conditional expectation of $B_i^{-8/N}$](../../ParticleIntrinsicLast.lean) is therefore at most $c_N=(1-8/N)^{-1}$. The estimate holds on every cloud and for every selector.

[Iterating on fresh event blocks](../../ParticleIntrinsicHistory.lean) and using the iid initial cloud gives the following [denominator bound](../../ParticleIntrinsicDenominator.lean) for every measurable index $J$, even one inspecting the whole input,
$
 \mathbb E[T_J(L)^{-8}]
 \le e^8\, c_N^{2N}\le e^{40}.
$
This argument uses conditional expectations throughout. Successive births may be dependent. The ratio's scaled fourth moment is bounded by the sum of the scaled centred numerator's eighth moment and the inverse eighth moment of the denominator, using $|X/D|^4\le |X|^8+D^{-8}$ with $X=\sqrt N\,T_J(L(u-c))$. For this last step the stopped total bounds apply at the two specified searches. The arbitrary-index statement concerns the reciprocal bound alone. Uniform integrability then identifies the actual bias and variance limits on the original rows.

### Lean calls

For `D : Run ν up hm` use `obtain ⟨t,V,stop,hV,both⟩ := position_raw D hδ` at any fixed positive tolerance. Select the fitted rule with `both _ (Or.inl rfl)` or the deterministic reference with `both _ (Or.inr rfl)`. Take `.1` for the uncapped search or `.2 H hH` for a finite search with the usual margin. Use `linear_reports D hδ stop hf bf` for a general measurable mark with `bf : ∀ x, |f x| ≤ B * (1 + position x)`. The [cylinder-weighted position example](CheckExtensions.lean#L5198) makes the unbounded mark depend on both coordinates. For an abstract supplied lift these calls take `[MeasurableEq (ℝ × Y)]`. The construction `sampler ν (decreasing ν) hm` takes `[StandardBorelSpace Y]`.

The intermediate API `position_reports ν D ha` also compares the clipped output. The following example uses `position_raw` and imposes no upper bound on the stopping index.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Menu ParticleReview.Intrinsic
variable {m : ℕ} {hm : 0 < m} {δ : ℝ}

example (D : Run coin up hm) (hδ : 0 < δ) :
    ∃ V : ℝ, 0 ≤ V ∧
      let C := (decreasing coin).fitted
      let J := D.mixed.targetIndex C down δ
      Mix.Report (targetLaw (Plateau.witness m hm) (prior coin))
        (fun n ζ => D.mixed.targetPosterior C down position n ζ (J n ζ)) 1 V := by
  obtain ⟨_,V,_,hV,both⟩ := position_raw D hδ
  exact ⟨V,hV,(both _ (Or.inl rfl)).1⟩
```

For a separate demonstration of the logarithmic-deadline criterion at prescribed remaining mass `a`, use the following call.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Intrinsic MeasureTheory Filter Set

example {m : ℕ} {hm : 0 < m} (D : Run coin up hm) {a : ℝ} (ha : a ∈ Ioo (0:ℝ) 1) :
    ∃ V : ℝ, 0 ≤ V ∧
      let C := (decreasing coin).fitted
      let J := fun n => D.mixed.deadlineIndex C down (tolerance a) (Real.log (population n)) n
      Mix.Report (Menu.targetLaw (Plateau.witness m hm) (prior coin))
        (fun n ζ => D.mixed.targetPosterior C down position n ζ (J n ζ)) 1 V := by
  obtain ⟨V,hV,both⟩ := position_reports coin D ha
  have ht := Real.tendsto_log_atTop.comp Growing.population_tendsto
  have hh : ∃ b > -Real.log a, ∀ᶠ n in atTop, b ≤ Real.log (population n) :=
    ⟨_,lt_add_one _,ht.eventually (eventually_ge_atTop _)⟩
  exact ⟨V,hV,((both _ (Or.inl rfl)).2 (fun n => Real.log (population n)) hh).2
    ⟨1,zero_lt_one,Eventually.of_forall fun _ => by simp⟩⟩
```

## Verification

Run `lake env lean research/particle-landscape/IntrinsicTargets.lean` from the project root. The [20 contracts](IntrinsicTargets.lean) import only `ParticleExtensions`. The [13 examples](CheckExtensions.lean#L5107) include the fixed deadline, the sign cylinder and the two-ray sampler. The [rational checks](check_intrinsic.py) enumerate labelled births and ties, affine cut integrals, rare-cloud bounds, a rational width at equality in the deletion inequality and the inverse-product estimates. They also verify the product bound through two events beyond the initial population on a rational score grid. The [project recheck](next-session.md#recheck-from-the-project-root) also covers the public import and compiled axiom audits.
