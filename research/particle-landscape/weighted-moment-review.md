# From weak limits to actual variance on the Lomax product

30 December 2026 · [Programme review](progress-review.md) · [Proved weak laws](weighted-laws.md) · [Lean contracts](WeightedTargets.lean)

**Status.** This is a paper argument for the next proof. The current [Lean conclusion](../../ParticleWeightedReports.lean#L24) stops at two marginal Gaussian limits. The argument below supplies a candidate mean-square comparison on the original rows and a test at the endpoint. It has no Lean verification yet.

## Claim to check

Keep the [product sampler](../../ParticleIntrinsicSampler.lean) with $N=n+2$, a fixed positive number $m$ of attempts, $z=(1+x)^{-1}$, $L=1-z$, $u=x^\gamma g(y)$, $|g|\le1$ measurable and $0<\gamma<1/2$. The radial prior $\mu$ has uniform rank, independent of $y\sim\nu$. Use the [exact completed total](../../ParticleMenuTargetNumbers.lean#L43) $T_j$, including the live mean with weight $v_j=e^{-j/N}$. Write $J$ for the first strict post-replacement hit at fixed $\delta>0$. On a finite search the report index is the hit or the last completed event, whichever comes first, with the latter used on a miss.

For each selector tracking the reference in [WeightedLaws](../../ParticleWeightedReports.lean), take either $Y_N=T_J(Lu)$ with centre $a=\pi(Lu)$, or $Y_N=T_J(Lu)/T_J(L)$ with centre $a=2\pi(Lu)$. Use zero at a zero denominator. For each statistic let $V$ denote its own Gaussian variance in that theorem. The proposed addition is

$$
\sqrt N(\mathbb E Y_N-a)\longrightarrow0,\qquad
N\operatorname{Var}(Y_N)\longrightarrow V .
$$

The same claim applies to deterministic deadlines eventually beyond $t_\delta$ by a fixed positive margin. Each rule uses its own search. No strict positivity of $V$ is asserted.

The [probability bound](../../ParticleWeightedBound.lean) alone cannot do this. Integrating a bound proportional to $\epsilon^{-2}$ against $2\epsilon\,d\epsilon$ loses control at infinity. The [inverse eighth moment](../../ParticleIntrinsicDenominator.lean) is for the opposite orientation, with score $z$. The present ratio can use the location of the residual instead.

## 1. Control the square up to the first low cut

Choose a fixed $H>t_\delta$ large enough that $(1+\delta)e^{-H}<\delta/4$. Put $K=\lfloor NH\rfloor$ and $c=e^{-H}/4$. This is an analysis horizon and can exceed the reporting deadline. Apply the [radial trim](../../ParticleWeightedTrim.lean) to $f=Lx^\gamma$. For $S_b=\{z<c,\ |f|>b\}$ take

$$
h_b=f1_{S_b}-\frac{\mu(f1_{S_b})}{c}1_{\{z<c\}} .
$$

It is supported on $z<c$, has $\mu h_b=0$ and $I_b=\mu(h_b^2)\to0$. Put $F_b=h_b g$. The approximating numerator $Lu-F_b$ has the original mean. It equals $Lu_b$ for a bounded measurable $u_b$ obtained by subtracting $F_b/L$ from $u$ on $z<c$ only. There $|f-h_b|\le b+|\mu(f1_{S_b})|/c$ and $L>1-c$. Off that cut $x$ is bounded. The stopping test always uses $L$.

Let $\tau$ be the first cloud index with maximum rank strictly below $c$, possibly zero. Write $S_j$ for the live sum of $F_b$, $Q_j$ for the sum of its squares and $E_j=S_j^2+Q_j+NmI_b$. Until $\tau$ the victim mark vanishes. For maximum rank $a_j\ge c$ the [birth mean](../../ParticleWeightedBirth.lean) gives

$$
\mathbb E(S_{j+1}\mid\mathcal F_j,o_j)
=\left(1+\frac{(1-a_j)^m}{N-1}\right)S_j ,
$$

where $\mathcal F_j$ contains the completed history and $o_j$ is the fresh order. Thus $|S_{j\wedge\tau}|$ is a nonnegative submartingale by conditional Jensen. The [one-step energy estimate](../../ParticleWeightedEnergy.lean#L61) applies before exit and freezing preserves its upper bound. Iteration from the [iid start](../../ParticleWeightedPath.lean) gives $\mathbb E E_{K\wedge\tau}\le e^{4H}N(2+m)I_b$. Doob's $L^2$ inequality now yields

$$
\mathbb E\max_{j\le K\wedge\tau}N|T_j(F_b)|^2
\le \frac4N\mathbb E E_{K\wedge\tau}
\le 4e^{4H}(2+m)I_b . \tag{1}
$$

Indeed $T_j(F_b)=v_j S_j/N$ up to and including exit. The first deletion with a possibly nonzero residual comes at $\tau+1$. For just the report one can freeze the energy also at the first hit or the deterministic cap, whichever comes first, and omit Doob's factor four. The gap at $j$ is $\mathcal F_j$-measurable. Use $+\infty$ for a missing first hit before taking any minimum.

## 2. Isolate bad events using bounded totals

Keep the value of a rank when $z\ge c$ and record a single symbol when $z<c$. The two bounded marks $A=1_{\{z<c\}}$ and $B=1-\max(z,c)$ depend only on this information. Their means are $c$ and $(1-c^2)/2$. Define

$$
D_N=\{\tau\le K\}\ \cup\
\left\{\min_{0\le j\le K\wedge\tau}T_j(B)<1/4\right\}.
$$

For each integer $q\ge0$, $\Pr(D_N)=o(N^{-q})$. At exit the live term alone gives $T_\tau(A)\ge e^{-H}=4c$. The other event requires a fixed downward deviation since $\pi B>1/4$. For either bounded mark the scaled supremum of the completed error has every fixed even moment uniformly in $N$. Apply Markov with order $2(q+1)$. The inputs are [mixedControlled](../../ParticleMixPrior.lean#L26), [markedControl_moments and the completed bound](../../ParticleAdaptiveMarkedMoments.lean#L76), and [transfer of totals on the common event](../../ParticleMenuNumbersTransfer.lean#L37). This argument strengthens the rate needed from the existing [floor lemma](../../ParticleWeightedFloor.lean), which only states convergence in probability.

Off $D_N$, $T_j(L)\ge T_j(B)\ge1/4$ throughout the prefix. For large $N$ the gap at $K$ is at most $(1+\delta)v_K-\delta/4<0$. Thus the full search hits by $K$. An earlier deadline gives an index at most $K$ even if it misses. A later deadline agrees with the full search on this event. Equation (1) bounds the contribution there for the numerator, and multiplying by 16 suffices for the squared ratio error.

## 3. Pay for the exceptional rows

**A short proof for powers.** Write $s=\min_i B(X_{0,i})>0$ almost surely. Every birth has rank at most the deleted maximum, including after rejections. Every deletion score is at least $s$. The live remainder is at most $v_j$, and the dead sum is at least $s(1-v_j)$. Hence every search index is bounded almost surely by

$$
M=1+\left\lfloor N\log\left(1+\frac1{\delta s}\right)\right\rfloor .
$$

The added event enforces strictness. For $0<u<1-c$, $\Pr(s\le u)\le Nu$. Integrating the tail of $-\log s$ above $\log N$ gives $\|M\|_2=O_\delta(N(1+\log N))$.

Both [proposal branches](../../ParticleIntrinsicRefresh.lean#L22) draw the radial coordinate from $\mu$ at every attempt. Conditional on the initial row, each future proposed radius has this law, regardless of the preceding choices. All reported states have radial coordinates among the $N$ initial draws and at most $mM$ proposed draws. For $2<p<1/\gamma$, $\mu|h_b|^p<\infty$ for fixed $b$. If $W_b$ is the largest absolute $h_b$ in this list, then
$\mathbb E W_b^p\le (N+m\mathbb E M)\mu|h_b|^p$ by summing powers. Here $M$ depends only on the initial row.

The total error is at most $W_b$ by positivity and unit total weight. The ratio error is at most $W_b/(1-c)$ because $|F_b|\le W_b L/(1-c)$ at every evaluated state. This bound covers arbitrarily small denominators. For fixed $b$ the exceptional contribution is at most

$$
\frac{N}{(1-c)^2}(\mathbb E W_b^p)^{2/p}\Pr(D_N)^{1-2/p}=o(1).
$$

One takes $N\to\infty$ before sending $b\to\infty$. The same list with $x^\gamma$ in place of $|h_b|$ bounds both original reports because $0\le L\le1$ and the ratio is a weighted average. This proves square integrability on every row. A fourth moment of the original mark would exclude $\gamma\ge1/4$.

**Concrete first test.** Take the [one-bit observable](../../ParticleWeightedReports.lean) with $\gamma=3/8$. The choice $p=5/2$ gives $p\gamma=15/16$. Use $q=10$ in §2. The exceptional cost is bounded by a constant depending on the trim times $N^{9/5}(1+\log N)^{4/5}\Pr(D_N)^{1/5}$, which vanishes. For just a fixed deadline, replace $M$ by the deterministic number of available events in the list bound. This avoids the logarithm and the random sum.

**A refinement using only the second moment of the residual.** Reveal only the coarsened initial and proposed ranks, the independent deletion priorities and the raw uniform slots in $\{1,\ldots,N-1\}$. Exclude the selected parent labels, branch coins, auxiliary draws and fitted weights. A parent label after exit can disclose a comparison between hidden ranks. The proposed ranks before the strict test are iid uniforms independent of the initial ranks and these priorities and slots. To justify this on the native sampler, iterate [the attempted draw law](../../ParticleMenuNative.lean#L98) conditional on the current seed, selected weight and preceding attempts. The radial marginal is always $\mu$. Each fresh block uses independent inputs. Equivalently construct this radial history from iid uniforms by equality of the successive conditional laws.

Until all ranks are hidden, the maximum and all ties at it are visible. A hidden proposal always passes and a visible proposal uses the exact strict comparison. A copied rank keeps its symbol. Thus $\tau\wedge K$, the exit indicator, $D_N$ and $M$ are determined by this information. The actual fit, the actual hit and the signs need not be determined. Given this information each hidden draw has conditional second moment $I_b/c$ for $h_b$, and each visible draw contributes zero. Charging each distinct input once instead of counting copies gives

$$
N\mathbb E[1_{D_N} W_b^2]
\le \frac{NI_b}{c}\mathbb E[1_{D_N}(N+mM)]
\le \frac{NI_b}{c}\Pr(D_N)^{1/2}\|N+mM\|_2=o(1)I_b .
$$

For this refinement it matters that the exceptional event is defined without inspecting the hidden ranks. Conditioning on an actual late hit would need another argument.

**Finite check.** [Two events on six ranks](check_moment_review.py) give 1,306,368 labelled paths in 163,840 classes determined by the revealed information. The exit and lower-bound test agree within every class. The hit outcome varies in 3,772 classes. The test checks both path bounds and the conditional sum of squares exactly, including ties. It uses rational weights, a different cut and a different lower threshold. It tests the conditioning argument only.

## 4. Transfer the moments and test the boundary

Let $Y_{N,b}$ be the corresponding bounded report at the same index. Combining the estimates gives

$$
\limsup_N \mathbb E\,N|Y_N-Y_{N,b}|^2\le64e^{4H}(2+m)I_b .
$$

The [bounded stopped](../../ParticleMenuStop.lean) and [deadline](../../ParticleMixDeadline.lean) results give convergence of the first two scaled moments for each $b$. Together with their Gaussian limit, this gives uniform integrability of the squares of $\sqrt N(Y_{N,b}-a)$. The comparison transfers this property to $\sqrt N(Y_N-a)$ squared. Indeed on any event the latter integral is bounded by twice the approximating integral plus twice the mean-square error. Choose $b$ first for the limsup and then handle the finitely many early rows by integrability. The [proved weak laws](../../ParticleWeightedReports.lean) now identify both limiting moments. This step uses each statistic separately.

**Boundary check.** For $g=1$ and $\gamma\ge1/2$ the second moment of the original stopped numerator is infinite on every row, also at any finite deadline. On the event that every initial $L_i\ge1/2$, all search indices are bounded by the deterministic $M$ above with $s=1/2$. The [initial contribution bound](../../ParticleIntrinsicLower.lean) gives
$T_J(Lx^\gamma)\ge e^{-M/N}L_1x_1^\gamma/N$.
The other $N-1$ initial restrictions are independent of the first coordinate and have positive probability. The first draw still has infinite weighted second moment on $L_1\ge1/2$. The ratio is at least the numerator there. A Lean test should assert failure of square integrability directly, since converting an infinite extended value to a real gives zero. This gives no distributional conclusion at the boundary.

## A separate test for unbounded evidence

Keep the same rank and transition and take $L_\beta=z^{-\beta}$, $0<\beta<1/2$. The score is now also used to stop. Here $Z_\beta=1/(1-\beta)$ and the fluid live remainder is $e^{-(1-\beta)t}/(1-\beta)$, giving $t_\delta=\log(1+1/\delta)/(1-\beta)$. The existing bounded-score stopping theorem does not apply.

For a fixed deadline $H>t_\delta$, subtract the centred trim below $c=e^{-H}/4$ from the payoff alone, keeping the original rank. Before exit the residual has zero dead sum and its live term equals its total. Its fluid live integral is zero throughout this horizon. Thus (1) and the exit estimate control the difference of gaps. Uniform control of [both live and completed errors](../../ParticleAdaptiveMarkedMoments.lean#L69) for the bounded payoff localizes the original crossing.

Evaluate each trimmed total at that same original index. It is consistent and bounded by $K$, so a [bounded total CLT](../../ParticleMenuLaw.lean) and the bounded supremum moments apply. For the exceptional event $\{\tau\le K\}$ the list in §3 now has deterministic size $N+mK$. Use $2<p<1/\beta$. This gives the same mean-square approximation for the evidence. The limiting Gaussian standard deviations of the trims are Cauchy by the $L^2$ triangle inequality on the common rows. Hence the fixed-deadline weak and moment limits should follow without a prior unbounded-score CLT.

For the uncapped search the bound $v_j$ on the live remainder used to derive $M$ no longer holds. A high score can itself delay the hit. Uncapped moment transfer needs a separate estimate. A singularity at early deletions, as in the proposed decreasing-score $x^\gamma$ test with $1<\gamma<3/2$, also falls outside (1).
