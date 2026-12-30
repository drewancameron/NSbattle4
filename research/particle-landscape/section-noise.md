# Root-scale concentration for exact shared sections

**30 December 2026.** [`SectionRun.quiet_root` and `SectionRun.root`](../../ParticleSectionRoot.lean) remove the $\sqrt{\log N}$ loss in the earlier [single-grid estimate](section-laws.md). Lean proves the family and chaining arguments below, with the geometric majorants given at the end of the chaining proof. The [Gaussian argument](section-gaussian.md) uses these bounds on the actual direct noise.

Use `Growing.SectionRun`, $N=n+2$, $H\ge0$ and $k=\lfloor NH\rfloor$. Fix one deterministic measurable mark with $|f|\le1$. Use the same [record and source](../../ParticleSectionNoise.lean) as in the concentration proof. Denote them by $R_j(g)$ and $Z_j(g)$. In particular, $R_j(g^2)$ counts the initial squared marks and one squared mark per birth. A death leaves this sum unchanged because its mark moves from the live list to the past list.

## A finite family on the direct row

Let $\mathcal G$ be a nonempty finite indexed family of measurable unit marks with $\pi g^2\le s^2$ for $s\ge0$. Put $t>0$, $\alpha=\log|\mathcal G|+t$ and
$$B=(1+4/(N-1))^k(2Ns+\alpha).$$
[`source_family_bound`](../../ParticleSectionFamily.lean) proves the following for the direct labelled noise law, also with any larger exponent in the threshold.
$$
\Pr\{\exists j\le k,\ g\in\mathcal G:\ |Z_j(g)|\ge 2\sqrt{B\alpha}+4\alpha\}
\le 3e^{-t}.
$$

The [historical family inequality](../../ParticleSectionTail.lean) at $p=q=2$ applied to $g^2$ already bounds the chance of any $R_j(g^2)\ge B$ by $e^{-t}$. To use that **observed** square sum directly, fix $0<u\le1/2$ and either sign $\sigma\in\{-1,1\}$. For $|x|\le1/2$,
$$e^{x-x^2}\le1+x.$$
This follows by differentiating $\log(1+x)-x+x^2$, whose derivative is $x(1+2x)/(1+x)$. For the next birth mark $Y$ and its prediction $m$ given the completed past,
$$
\mathbb E[\exp(\sigma u(Y-m)-u^2Y^2)\mid\text{past}]
\le e^{-\sigma um}(1+\sigma um)\le1.
$$
Here $m$ averages the fresh order, uniform survivor and birth noise. The same calculation with $m=\pi g$ applies independently to the initial labels. Thus
$$W_j=\exp(\sigma u Z_j(g)-u^2R_j(g^2))$$
is a nonnegative supermartingale with $\mathbb E W_0\le1$. The [one-step inequality](../../ParticleSectionTilt.lean) and [stopped wealth bound](../../ParticleSectionWealth.lean) use the indicator of no previous threshold crossing. The stopped expectation at $k$ is at most one. This pays $e^{-\alpha}$ once for crossing $e^\alpha$ at **any** $j\le k$, including zero. A union over the two signs and the family costs $2e^{-t}$. On $R_j(g^2)<B$, a source of magnitude at least $uB+\alpha/u$ forces such a crossing. Choose $u=\min(1/2,\sqrt{\alpha/B})$. The threshold is $2\sqrt{B\alpha}$ when uncapped, and at most $4\alpha$ when capped.

## From compositions at two resolutions to the whole grid

Write $T_a f=1_{\{z<a\}}K_a f$ as in the [grid proof](../../ParticleSectionGrid.lean). For a bounded measurable difference $h$, positivity gives $|T_a h|\le T_a|h|$. Apply `sectionStep_invariant` to $|h|$ to obtain $\pi|T_a h|\le\pi|h|$, including differences bounded by two. For a unit mark and $a\le b$, use [`sectionStep_strip_le` and `sectionStep_strip_integral`](../../ParticleSectionStrip.lean) on $z<a$ for an integrated cost at most $2(b-a)$. On $a\le z<b$ only $T_b$ contributes, at cost at most $b-a$ by uniformity. Thus $\pi|T_a h-T_b h|\le 3|a-b|\le4|a-b|$ for $|h|\le1$, with no restriction to the final grid. Replace one letter at a time in two depth-$d$ compositions $F,F'$ with the same leaf $f$ or $1$ and corresponding cuts at distance at most $\Delta$. For $g=(F-F')/2$,
$$\pi g^2\le\pi|g|\le2d\Delta.$$

Let $L=\lceil\log_2(N^2)\rceil$. For every [final word](../../ParticleSectionWords.lean) round each cut down to multiples of $2^{-\ell}$ for $\ell=0,\dots,L$. Append the original word at level $L+1$ and use zero as the predecessor at level zero. Take all half differences of child and predecessor at each level. Each rounded word determines its predecessor, so there are at most $2(2^\ell+1)^d$ pairs per rounded level. At the last level there are $2(N^2+1)^d\le 2(2^{L+1}+1)^d$ original indices. For $\ell\ge1$ take $\Delta=2^{1-\ell}$. The family bound applies with $s_0=1$ and $s_\ell=\min(1,\sqrt{2d\,2^{1-\ell}})$ for $\ell\ge1$.

Use $t=v+d+\ell+2$ for $v\ge0$. Summing $3e^{-t}$ over all $d,\ell\ge0$ costs at most $3e^{-v-2}/(1-e^{-1})^2$. The finite depth needed in Lean is $d\le k+1$. Since $(1+4/(N-1))^k\le e^{8H}$, each threshold is bounded by a constant depending only on $H$ times
$$\sqrt{N s_\ell\alpha}+\alpha,\qquad
\alpha\le C(1+v+d)(1+\ell).$$
The square-root terms sum to at most $C_H\sqrt N(1+v+d)$ by summability of $2^{-\ell/4}\sqrt{1+\ell}$. The linear terms sum to at most $C(1+v+d)(L+2)^2$, also bounded by $C'\sqrt N(1+v+d)$ for all $N\ge2$. Double the sum to undo the half differences. Linearity of $Z_j$ telescopes back to the final words.

### Constants in Lean

[The Lean implementation](../../ParticleSectionLevel.lean) instead uses the following majorants, including the last jump from rounded to original cuts.
$$
t=v+d+\ell+1,\qquad s_\ell=2(d+1)(3/4)^\ell,\qquad
\alpha_\ell=6(d+1)(\ell+1)(1+v).
$$
[Half differences](../../ParticleSectionPairs.lean) pay $3e^{-t}$ per level. [Telescoping](../../ParticleSectionChaining.lean) and summing the geometric tail give $6e^{-(v+d)}$ for the full word family at one depth and $12e^{-v}$ for all depths. [The sum of thresholds](../../ParticleSectionChainBudget.lean) is bounded by $(d+1)C_H(1+v)\sqrt N$. [The deterministic recursion](../../ParticleSectionRootClose.lean) now accepts an arbitrary source threshold. With the mesh at excess $v$ the cost is at most $14e^{-v}$. This covers centred records, the cut and next prediction across all event indices for each deterministic test.

The [local family proof](../../ParticleSectionLocalFamily.lean) uses the finite family estimate differently. It retains the logarithm of the cardinality and exploits small prior mass instead. [`SectionRun.small_tests`](../../ParticleSectionSmallTests.lean) controls polynomial families with $\pi|g|\le M\log N/\sqrt N$ at once.

## Including the deterministic live masks

**Separate path question.** For the completed total, [`SectionRun.live_bound`](../../ParticleSectionLiveBound.lean) suffices at individual deterministic times. The following possible strengthening is analytical. The masks in [`PathGood`](../../ParticleSectionPath.lean) range over event indices. A fresh union bound over them would reintroduce a logarithmic loss. Instead allow a leaf $h$ or $1_{\{z<r_j\}}h$, with $h=f$ or $1$ and $0\le j\le k$. Round the mask threshold as one extra coordinate. A change by $\Delta$ in that coordinate costs at most $\Delta$ in $L^1(\pi)$ by uniformity of $z$. Use $d+1$ in place of $d$ in the bound for $s_\ell$.

At intermediate levels the number of pairs is at most $4(2^\ell+1)^{d+1}$. At the last level there are at most $2(k+2)(N^2+1)^d$ original words, and $k+2\le (H+1)(2^L+1)$ for $N\ge2$. This changes the bound on $\alpha$ only by constants depending on $H$. The added mask therefore has the same summable estimate. Combined with [deterministic trimming](../../ParticleSectionTrim.lean), this would give a root-scale bound for the maximum live error against the discrete centre. A path limit also requires control of increments. The argument gives no shell correction for live fluctuations.
