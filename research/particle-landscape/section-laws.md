# Exact shared sections at a random cut

[Public contracts](SectionTargets.lean) · [Examples](CheckExtensions.lean#L4670) · [Growing pools](growing-laws.md) · [Handoff](next-session.md)

**30 December 2026.** A section can have arbitrarily small positive mass below the current cut. For one fixed bounded measurable mark, the exact sampler tracks the record, cutoff, live mean and completed total through every completed event on a fixed horizon. At a fixed positive tolerance, the first strict stop, total and posterior are consistent. The probability of any fixed error is smaller than every inverse population power. A [growing pool](../../ParticleSectionPool.lean) inherits consistency by comparison. The [root-scale source estimate](section-noise.md) is now formalised. Lean proves [joint Gaussian laws and scaled covariance limits](section-gaussian-lean.md) for bounded completed totals and posterior averages.

## Sampler and hypotheses

Use $N=n+2$ independent initial labels of law $\pi$. At event $j+1$ a fresh order breaks ties at the current maximum rank $a$. Remove one such label. Pick uniformly among the $N-1$ survivors, including everyone tied at $a$. From that parent $x$ sample $w\sim D(x,\cdot)$ once. The exact move draws from $Q_w$ restricted to $z<a$ and normalised, retaining $x$ if this section is null. The pool uses the same $w$ throughout its fresh candidates, with one vote for the parent and one vote per strictly passing index.

The [direct implementation](../../ParticleSectionTransfer.lean) `S.sectionRun h hu` uses `S : Shared.Draws D Q z ρ ν`. Check

* `h`, the joint law $\pi(dx)D(x,dw)=\eta(dw)Q_w(dx)$,
* `hu`, the uniform law of the measurable rank $z$ under $\pi$,
* `[∀ w, NullSingletonClass ((Q w).map z)]`, atomlessness of the rank under **every** $Q_w$.

There is no uniform lower bound on the mass of a section. The [abstract result](../../ParticleSectionConcentration.lean) `Growing.SectionRun` also accepts another simulator with the stated law at eligible seeds, the maximal bound `BirthBound` and ordered histories almost surely. These path estimates use the original labelled history law `Pool.directLaw`. The estimates of sets via `Measure.real` allow outer probability.

For stopping assume a standard Borel state space, bounded measurable $L\ge0$, $\{L>0\}=\{z<a_0\}$ almost surely for $0<a_0\le1$ and fixed $\delta>0$. The calls below need no additional lower bound on the chance of a positive birth.

```lean
import ParticleExtensions
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory
open scoped ProbabilityTheory
open ParticleReview.Shared

example {X W U V : Type} [MeasurableSpace X] [StandardBorelSpace X]
    [MeasurableSpace W] [MeasurableSpace U] [MeasurableSpace V]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} [∀ w, NullSingletonClass ((Q w).map z)]
    (S : Draws D Q z ρ ν) (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q)
    (hu : π.map z = unitDraw) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) {a δ : ℝ} (ha : 0 < a) (ha1 : a ≤ 1)
    (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) (hδ : 0 < δ) :
    ∃ t, Growing.SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t ∧
      S.Tracks false π (subpowerPool false) L δ := by
  obtain ⟨t,stop,_,cmp⟩ := S.section_laws h hu (subpower_lower false) hL h0 hb ha ha1 hs hδ
  exact ⟨t,stop,cmp⟩
```

For exact sampling alone use `(S.sectionRun h hu).stopped hL h0 hb ha ha1 hs hδ`. Given `⟨t,stop⟩`, `stop.reports hf bf hε` gives the two searches for a bounded mark $f$. The crossing precedes the choice of mark.

For a [physical score with atoms](../../ParticleSectionPhysical.lean), take the prior $\pi\otimes\mathrm{Unif}$ on pairs and use `RandomRank.rank π L`. Check the joint law on pairs and the conditional rank hypothesis there. A fresh independent tie uniform cannot split a conditional atom on a score level of zero prior mass. Given positive mass `ha` above zero, use `obtain ⟨t,stop,arr,reports⟩ := S.section_score h (Shared.subpower_lower true) hL h0 hb ha hδ`. The [uncapped example](CheckExtensions.lean#L4718) and [deadline contract](SectionTargets.lean#L141) use `reports hf bf hε`. The total tends to $\int f\,d\pi$, the posterior to $\int Lf\,d\pi/\int L\,d\pi$ on the original state space.

## Why choosing the cut from the cloud is safe

Let $R_j(f)$ sum $f$ over the live labels after $j$ replacements plus each earlier victim, counting multiplicities. This equals the initial sum plus all births. Write $K_a$ for the section move at cut $a$ and $T_a f=1_{\{z<a\}}K_a f$. Fix $|f|\le1$.

1. **Control a whole interval of cuts.** For $\ell\le u\le v\le b$ and $g=1_{\{\ell\le z<b\}}$, the [strip inequality](../../ParticleSectionStrip.lean) gives $|K_v f-K_u f|\le2K_b g$ at every seed, including the null fallback. For $a\in[\ell,b]$ this implies $|T_a f-T_\ell f|\le4W$ with $W=(g+T_b g)/2$. Strict balance gives $\pi W\le b-\ell$.
2. **Control all prefixes at once.** Use [cells](../../ParticleSectionGrid.lean) of width $N^{-2}$ with left endpoints $i/N^2$, $0\le i\le N^2$, including a final cell starting at one. The [maximal inequality](../../ParticleSectionMaxMix.lean) and [historical tail](../../ParticleSectionTail.lean) bound all $R_j(W)$ and all shell multiplicities $R_j(1_{\{z=a\}})$ simultaneously for $0\le j\le k$. Except for probability at most $2e^{-t}$ the bound is
   $$B=(1+4/(N-1))^k\big(2+\log(N^2+1)+t\big).$$
3. **Account for tied parents.** The strict part of the record below the actual cut contains only live labels. [Add the surviving boundary labels](../../ParticleSectionSurvivors.lean) and average over the order and parent. For the cell containing the realised cut, the [prediction estimate](../../ParticleSectionDrift.lean) gives
   $$|N\,p_j(f)-R_j(T_\ell f)|\le1+5B.$$
   Here $p_j(f)$ is the conditional mean of the next birth mark before the fresh order. The extra one pays for the survivor normalisation. The same cell works for every measurable unit mark. For $k=\lfloor NH\rfloor$ and $t=A\log N$ the cost is $o(\sqrt N)$ at fixed $H,A\ge0$.

## From a single prediction to the whole horizon

The [discrete centre](../../ParticleSectionFluid.lean) uses $r_j=(N/(N+1))^j$, $I_j(f)=r_j^{-1}\int_{z<r_j} f\,d\pi$ and $F_j(f)=N\pi f+\sum_{i<j}I_i(f)$. Below $r_j$ the density of $F_j$ relative to $\pi$ is $N/r_j$, so its strict count there is exactly $N$. The density everywhere is at least $N$. This turns a count error into a cut error.

For a deterministic unit mark, [centred noise](../../ParticleSectionNoiseTail.lean) $Z_j(f)=R_j(f)-N\pi f-\sum_{i<j}p_i(f)$ has tail
$$\Pr(|Z_j(f)|\ge b)\le2\exp((N+j)u^2-ub),\qquad 0<u\le1.$$
Apply this to [all compositions](../../ParticleSectionWordTail.lean) of $d$ grid operators $T_\ell$ acting on $f$ or $1$. There are $2(N^2+1)^d$ choices. The tilt $\sqrt{\log N/N}$ pays for the union with threshold $(d+1)(A+H+6)\sqrt{N\log N}$.

Write $E_{j,d}$ for the largest absolute record error relative to $F_j$ at depth $d$. Put $C=2e^H+2$, $R=(A+H+6)\sqrt{N\log N}+1+5B$ and $M=R e^{5CH}$. The count uses depth one and the next prediction adds one operator. On $j\le k$, $j+d\le k+1$ the [recursion](../../ParticleSectionRecurrence.lean) gives
$$E_{j,d}\le(d+1)R+\frac{C}{N}\sum_{i<j}(E_{i,d+1}+E_{i,1}+R)
\quad\Longrightarrow\quad E_{j,d}\le(d+1)R e^{5Cj/N}.$$

For one fixed mark, `SectionRun.concentration` gives the first two bounds below with failure at most $(2+4(H+1)^2)N^{-A}$. The [path result](../../ParticleSectionPath.lean) adds a strict count and a strict masked mark at each deterministic radius. All bounds then hold together through $k$ with failure at most $(2H+3)(2+4(H+1)^2)N^{1-A}$. These are $O_{H,A}(\sqrt{\log N/N})$ errors. The mark is fixed before the row, with no simultaneous supremum over all marks.

| Quantity after $j$ replacements, $s=j/N$ | Centre | Absolute error at most |
|---|---|---|
| Record $R_j(f)/N$ | $\pi f+\int_0^s e^v\int_{z<e^{-v}}f\,d\pi\,dv$ | $(M+2(H+1)H)/N$ |
| Maximum live rank, every order | $e^{-s}$ | $(3M+1+H)/N$ |
| Live mean | $I_j(f)$ | $2M/N$ |
| Live mean times $e^{-s}$ | $\int_{z<e^{-s}} f\,d\pi$ | $(2M+2H)/N$ |
| Completed total | $\pi f$ | $(6M+2)/N$ |

The [continuous centres](../../ParticleSectionContinuous.lean) account for the geometric clock. The [total proof](../../ParticleSectionTotal.lean) uses the exact width $e^{-(j-1)/N}-e^{-j/N}$ for death $j$. Rescaling extends the fixed-accuracy results to every bounded measurable mark.

## Stopping and transfer

The deterministic gap is $(1+\delta)\int_{z<e^{-s}}L\,d\pi-\delta\int L\,d\pi$. Its sign is strictly positive before the crossing and strictly negative after. The [uniform gap bound](../../ParticleSectionLLN.lean) localises the [first strict negative gap](../../ParticleSectionStop.lean) after replacement even when the empirical gap is nonmonotone. `History.index` uses zero on a miss. `History.deadline` returns the last completed index if the finite search misses. A deadline $b_n$ must eventually exceed the crossing by a fixed positive margin.

For exact draws, `Slice.Small` means $N^p\Pr(E_n)\to0$ for every natural $p$. It applies to missing any fixed horizon past the crossing, any fixed deviation of the uncapped index divided by $N$ from the crossing, and the union of the two report errors at either search. This leaves hitting almost surely on each fixed row open in general.

For the pool let $d=0$ for `false` and $d=1$ for `true`. If $m_n+1\ge N^{d+1}\exp(A\sqrt{\log N})$ eventually for every real $A$, `PoolSmall` gives $N^d\Pr(E_n)\to0$ for the report errors. `Shared.subpowerPool` takes $\lfloor N^{d+1}\exp((\log N)^{3/4})\rfloor$. The [comparison](../../ParticleSectionTransfer.lean) uses agreement through a horizon past the crossing. The [joint theorems in Lean](section-gaussian-lean.md#strict-searches-and-growing-pools) give stopped weak limits for $d=0$ and actual scaled bias and covariance as well for $d=1$. Live fluctuations requiring additional shell regularity are separate.

## Folded square

The [fair coin](../../ParticleSharedSquare.lean) selects the full prior or a line with the parent's first coordinate. At the half cut the line can have arbitrarily small positive mass. Take $L=1_{\{z<1/2\}}$ and $f=1_{\{z<1/4\}}$. The [gap](../../ParticleSectionSquare.lean) is $(1+\delta)\min(e^{-s},1/2)-\delta/2$, with crossing $\log(2(1+\delta)/\delta)$. At tolerance one the crossing is $\log4$ and the remaining mass is $1/4$. The total of $f$ tends to $1/4$ and its posterior to $1/2$ for every fixed positive tolerance.

```lean
import ParticleExtensions
open NestedSampling ParticleReview
open ParticleReview.Shared ParticleReview.Shared.Square ParticleReview.Location
open ParticleReview.Pool.Square (rank)

example {ε : ℝ} (hε : 0 < ε) :
    implementation.PoolSmall true prior (subpowerPool true)
      (fun n => {P | let j := History.index rank halfScore 1 n P
        ε ≤ |History.total rank quarterMark n j P - 1/4| ∨
        ε ≤ |History.posterior rank halfScore quarterMark n j P - 1/2|}) :=
  quarter_pool true one_pos hε
```

[Exact rational checks](check_sections.py) cover cell weights, labelled ties and the discrete centre. These finite tests exercise the identities independently of the atomlessness assumption used for the historical probability bounds.
