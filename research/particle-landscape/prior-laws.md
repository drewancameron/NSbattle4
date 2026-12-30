# Bounded adaptive totals, score atoms and structural zeros

**29 December 2026** · [Public acceptance checks](PriorTargets.lean) · [Examples](CheckExtensions.lean#L3792) · [Research priorities](extension-review.md#3-which-models-are-worth-extending)

**Follow-up.** [The physical menu theorem](menu-laws.md) treats target-coordinate adaptation and the actual bias and variance of stopped posterior estimates. The results on this page use the earlier Gaussian fit in auxiliary coordinates.

## What changed

The fitted Gaussian walk and its deterministic oracle now have a common scalar CLT for the completed total of **every bounded Borel mark**. This result applies directly to the original smooth models. There is also a new way to analyse arbitrary standard Borel priors using an auxiliary Gaussian walk. That distinction determines what the examples say about geometry.

| Question | Lean result | Conditions and limits |
|---|---|---|
| Can a discontinuous mark be reported on the original adaptive row? | [`adaptiveBorelTotalLaw`](../../ParticleAdaptiveMarkedLaw.lean) | Any bounded measurable mark. The same Gaussian variance works at every measurable index consistent for a given time. |
| Can we take a posterior ratio there? | [`adaptiveBorelPosteriorLaw`](../../ParticleAdaptivePosteriorLaw.lean) | Bounded mark and bounded positive payoff. [`adaptiveZeroPosteriorCLT`](../../ParticleAdaptiveZeroPosterior.lean) also handles a vanishing payoff with positive prior mean. |
| Can we order and report on a general target? | [`Conull.adaptiveAtomlessPriorCLT` and `Conull.adaptivePriorCLT`](../../ParticleAdaptivePrior.lean) | Positive bounded likelihood. A fixed auxiliary encoding handles every scale and tolerance. Every stream has a first strict hit. |
| What if the likelihood can be zero? | [`Conull.adaptiveFullPriorCLT`](../../ParticleAdaptiveZeroPrior.lean) | Nonnegative bounded likelihood, positive mass above zero. The prior includes the zero region. The probability of no hit goes to zero. |
| Can we use a finite search? | [`FullPriorStop.deadline`](../../ParticleAdaptiveDeadlineLaw.lean) | The deadline must lie strictly beyond the fluid crossing. The deadline and uncapped rules have the same limiting variances. |
| Can we start with positive likelihood instead? | [`RandomRank.stoppedSupportCLT`](../../ParticleSupportEndpoint.lean) and [`RandomRank.adaptiveStoppedSupportCLT`](../../ParticleAdaptiveSupportEndpoint.lean) | Conditional initialization plus an independent prior pilot of size $N$. Both include the actual variance of the product. |

Each posterior result is a marginal CLT. The signed total results at the uncapped hits also give the actual scaled bias and variance. The Gaussian variance may vanish. These theorems do not provide a fitted standard error, a joint process for all Borel live marks, or a shrinking-tolerance result.

## Why a bounded Borel mark is enough

Write $N=n+2$, $v_k=\exp(-k/N)$, $r_s=\exp(-s)$, $D_j$ for the point removed at event $j$ and $\eta_k^N$ for the live empirical measure **after** replacement $k$. The implementation uses
$$
T_k^N(f)=\sum_{j=1}^k(v_{j-1}-v_j)f(D_j)+v_k\eta_k^N(f).
$$
The [exact-width calculation](../../ParticleAdaptiveMarked.lean#L142) bounds the error in the root-$N$ projection by $2\|f\|_\infty/\sqrt N$ on every stream. The [weight correction](../../ParticleAdaptiveMarked.lean#L80) and [fractional birth correction](../../ParticleAdaptiveMarked.lean#L100) each cost at most $\|f\|_\infty/N$ before scaling. This includes the partial cell when observing $k=\lfloor Nt\rfloor$. Rejections, all copies and all tied survivors are retained.

Let $C_a=1_{\{\mathrm{mass}<a\}}$. The three [source coordinates](../../ParticleAdaptiveMarkedSource.lean) are the centered record fields for $f$, $C_{r_s}f$ and $C_{r_s}$. Call the limiting fields $X,Y,U$. If $\tau_a f$ denotes the shell mean, the [linear projection](../../ParticleAdaptiveMarkedMap.lean) is
$$
D_t(f)=r_t X_t+\int_0^t r_s\big[X_s-Y_s+(\tau_{r_s} f)U_s\big]\,ds .
$$
Its variance under the common physical source law is the limiting variance. On $[0,H]$ the operator norm is at most $1+H(2+\|f\|_\infty)$.

The key step is [integrating the absolute live comparison error](../../ParticleAdaptiveMarkedTrim.lean) before taking the row $L^2$ norm. G4.48–50 supplies almost-everywhere differentiation. G5.38–39 controls the comparison at these times. The [transfer to the raw rules](../../ParticleAdaptiveMarkedTransfer.lean) uses a fourth-moment bound and vanishing activation probability. Together with the [pathwise comparison](../../ParticleAdaptiveMarkedError.lean), this suffices even if the shell mean jumps at the observation time. Pointwise Gaussian convergence of the live mark would be false in general. See the [strict-cut example](extension-review.md#2-the-mechanism-worth-generalising).

For each $K_N$ with $K_N/N\to t$ in probability, [random evaluation](../../ParticleAdaptiveMarkedTime.lean) uses a horizon $H>t$ and continuity of the limiting projection. The centering $\pi f$ is constant. Neither optional stopping nor a fluctuation theorem for the index is required. For a bounded test $u$ and positive evidence $Z=\pi L$, the posterior center is $m=\pi(Lu)/Z$. The contrast $L(u-m)$ gives variance $\operatorname{Var}(D_t(L(u-m)))/Z^2$. With zero payoffs the normalized contrast is used directly. The ratio is set to zero when the denominator vanishes.

## What the auxiliary walk samples

For a target $\pi$ and score $L$ the [atomless construction](../../ParticleAdaptiveEncode.lean) maps a smooth plane prior to $\pi$ and identifies the smooth mass with $\pi\{L>L(x)\}$. With atoms the [pair construction](../../ParticleAdaptiveRandomEncode.lean) maps to $\pi\otimes U(0,1)$ and identifies mass with
$$
z(x,u)=\pi\{L>L(x)\}+u\,\pi\{L=L(x)\}.
$$
Smaller rank wins. One conull set works for every pairwise comparison. [Almost surely on each row](../../ParticleAdaptiveConull.lean), every live point, birth and deletion at every event belongs to it. A retained copy retains its coordinate. The coordinate of a new point comes from the proposed auxiliary state. Uniformity and independence under the prior do not imply fresh independent coordinates at successive proposals.

**The fitted covariance uses the two auxiliary coordinates.** The representation is existential and can require the score rank law and conditional sampling on score levels. It is not a general implementation that needs only pointwise likelihood evaluations. In particular the same smooth model can carry very different target geometries. Disconnected sets in the reported space do not force a Gaussian proposal in the plane to jump between separated physical modes. The next priority is a theorem for the actual transition in the box or target coordinates. A useful first case would fit bounded features of the survivors, add a fixed positive ridge, and prove the predictable kernel comparison along the moving cuts.

## Two concrete geometric checks

The [unequal tents](../../ParticleTwinPeaks.lean) use the uniform unit interval and $L(x)=\max(1,6-|8x-2|,5-|8x-6|)$. The [saddle calculation](../../ParticleTwinPeaksSaddle.lean) identifies the split at $x=9/16$. The [adaptive example](../../ParticleAdaptiveExamples.lean) uses one encoding for the following five cuts. The tolerance is chosen separately at each mass $a$ to give $t=-\log a$.

| Strict score threshold | Prior mass $a$ | Components in the unit interval |
|---|---|---|
| $13/4$ | $31/32$ | One |
| $7/2$ | $15/16$ | Two, separated by the excluded saddle point |
| $4$ | $3/4$ | Two with an open gap |
| $5$ | $1/4$ | One, the smaller peak has disappeared |
| $21/4$ | $3/16$ | One |

The interval formulas give cuts on the real line. Intersecting with the unit interval preserves the listed component counts. The interval for a peak is empty at and above its height. At level five the weak cut would also include the isolated point $3/4$. That point has zero prior mass, so switching to the weak cut changes the topology while leaving the mass unchanged.

At level three the mass is one and there is no positive-tolerance crossing. [`adaptive_rightMark`](../../ParticleAdaptiveExamples.lean) gives the posterior CLT for the indicator of $(5/8,7/8)$, the component containing the smaller peak at threshold four.

The [ridge example](../../ParticleCurvedRidge.lean) uses a uniform square and $L(x,y)=1+\exp(-64|y-x^2|)$. Each vertical section of a level set has at most two points, so the score law has no atoms. The strict band $|y-x^2|<w$ has mass between $w$ and $2w$ for $0\le w\le 1$. The adaptive result covers $0<w<1/2$ and [checks $w=1/128$](../../ParticleAdaptiveExamples.lean), where the part of the band inside the square is nonconvex.

## Two treatments of structural zeros

**Full prior.** Set $\alpha=\pi(L>0)>0$. Almost surely $L>0$ exactly when $z<\alpha$. The [fluid gap](../../ParticleAdaptiveZeroCrossing.lean)
$$
(1+\delta)\pi(L1_{z<r_t})-\delta Z
$$
is constant at $Z$ while the cut removes only zeros. It then decreases strictly through zero. At the first event $k\ge 1$ with live remainder strictly below $\delta$ times the dead sum, record $K=k$. Equality continues sampling. On a miss set $K=0$, so the report is the initial mean. The [index proof](../../ParticleAdaptiveZeroLLN.lean) gives consistency. [Higher moment control](../../ParticleAdaptiveZeroMoments.lean) yields vanishing root-$N$ bias and $N\operatorname{Var}(T_K^N)\to V$ for bounded marks.

The uncapped definition cannot detect a never-ending run online. [Finite search](../../ParticleAdaptiveZeroDeadline.lean) through $\lfloor NH\rfloor$ returns index zero on a miss by $H$, so the total is the initial live mean. For fixed $H>t_\delta$, each [miss](../../ParticleAdaptiveZeroDeadline.lean#L164), [disagreement with the uncapped index](../../ParticleAdaptiveZeroDeadline.lean#L170) and [fixed positive error in the rescaled index](../../ParticleAdaptiveZeroDeadline.lean#L176) has probability $o(N^{-q})$ for every integer $q\ge0$. This is a statement about the rank-encoded rows. The original algorithm that keeps raw score plateaus tied can behave differently. Under [pure copying](../../ParticleSupportMiss.lean), the all-zero initial event alone forces a miss and has probability $(1-\alpha)^N$. No such lower bound follows for a mutation that can generate positive states.

**Conditional prior with pilot.** Start a separate run on $\pi_+=\pi(\cdot\mid L>0)$. Extend $L$ by one outside the positive region for the every-stream statement. This patch is invisible on the good set. The fixed schedule requires reversible factors for $\pi_+$ and augments attempts with independent uniforms. The adaptive construction carries the auxiliary coordinate as above. For an independent $N$-draw pilot let $\widehat\alpha$ be the positive fraction. Report $\widehat\alpha\widehat Z_+$, even if the pilot is zero. The [product CLT](../../ParticleSupportProduct.lean) and [actual moments](../../ParticleSupportMoments.lean) give
$$
V=\alpha^2 V_+ + Z_+^2\alpha(1-\alpha).
$$
The second term is essential. The [two-plateau check](PriorTargets.lean) sets $L=4$ on $(0,1/4)$ and zero elsewhere. Then $Z=1$, $Z_+=4$ and the conditional total is almost surely four. The pilot accounts for the entire limiting scaled variance of three. Other pilot sizes and reuse of pilot points would require new arguments.

## Public calls

Import `ParticleExtensions` and open `NestedSampling ParticleReview`. The positive and full-prior statements both allow score atoms. Here `ht` proves that the fixed attempt count is positive, `hb` bounds the absolute likelihood and `hm` proves positive prior mass above zero.

~~~lean
obtain ⟨e,G,h,all⟩ := Conull.adaptiveFullPriorCLT π hL h0 hb hm ht
obtain ⟨t,stop⟩ := all hκ hδ
obtain ⟨V,hV,both⟩ := stop.total hL hb
obtain ⟨meas,clt,bias,var⟩ := both _ (.inl rfl)
obtain ⟨W,hW,post⟩ := stop.posterior hu bu
obtain ⟨_,_,_,_,finite⟩ := stop.deadline h h0 hb hm hκ hδ htH hu bu
~~~

Use `(.inr rfl)` for the oracle. The posterior call uses a measurable bounded target mark with proofs `hu` and `bu`. The deadline call uses the strict inequality `htH : t < H`. [Verification](next-session.md#recheck-from-the-project-root) · [Remaining priorities](extension-review.md#3-which-models-are-worth-extending)
