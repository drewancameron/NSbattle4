# Moving sets above the population mesh

**27 December 2026** · [Lean examples](CheckExtensions.lean) · [Results at and below the mesh](occupancy-review.md) · [Work order](proof-review.md)

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use the original Gaussian walk with $N=n+2$ and deterministic positive $\delta_N\to0$. Assume $N\delta_N\to\infty$. Let $K$ be the first strict uncapped physical hit. Measure the maximum rank $q_K$ and the live population **after replacement**. A visit means membership in a live population, including initialization and the last replacement. Proposals discarded during a walk do not count.

**[The law inside the band is proved](#inside-the-band).** The centered maximum and any finite list of strict-total deficits at deterministic levels asymptotic to $r_N$ converge [jointly to one Gaussian draw](#one-gaussian-draw-for-the-whole-band) in units of $s_N$. Its variance is the [E2 coefficient](../../ParticleE2Base.lean), strictly between zero and two. The [actual second moments](#actual-second-moments-at-the-strict-hit) converge to the same coefficient. The [thin strip formula](#thin-strips) now follows for every real offset.

**[28 December update](next-proofs.md).** The [Gaussian integral for live absence](../../ParticleBandAbsence.lean) is uniform in every deterministic Borel target. The [presence criterion](../../ParticleBandPresence.lean) tests the budget below every fixed offset. [Layer moments](../../ParticleBandLayerMoments.lean) and [observed-edge moments](../../ParticleBandEdgeMoments.lean) distinguish the layer at the fluid crossing from ties at the actual maximum. For levels $ur_N$ with $0<u\le1$ use the [projections with corrected evidence](../../ParticleBandProjectedCuts.lean).

## The crossing and the band

Let $t_N>0$ solve `remainderCentre M t = δ * deadCentre M t`. Write

$$
r_N=e^{-t_N},\qquad s_N=\sqrt{r_N/N},\qquad
v_k=e^{-k/N},\qquad L_N=\log(1/\delta_N).
$$

[`gaussian_cutoff_band`](../../ParticleBandCutoff.lean) proves
$$
q_K-r_N=O_{\Pr}(s_N).
$$
The [assigned weight error](../../ParticleBandWeight.lean) $v_K-r_N=o_{\Pr}(s_N)$ holds for **every** shrinking tolerance. Indeed $v_K=r_N\exp(t_N-K/N)$. The [weighted time bound](../../ParticleModerateEndpoint.lean) leaves a factor $\delta_N^{\min(1/2,2b/d)}$ after division by $s_N$.

For a strict cut at $a$, let $U_k(a)$ be the completed Gaussian total for its indicator. The [small-cut estimate](../../ParticleBandTotal.lean) gives one constant $B$ for any deterministic $a\in(0,2r_N]$ bounding the error $|U_k(a)-a|$ by $Bs_N$ through **all** $k$, outside a prescribed exceptional probability. The exceptional event can depend on $a$. Apply this twice at $r_N\pm As_N$, where $A>B+1$. Both levels eventually lie in the range because $r_N/\delta_N\to Z>0$ and $N\delta_N\to\infty$ imply $s_N/r_N=1/\sqrt{Nr_N}\to0$. Whenever $|v_k-r_N|<s_N$, the two totals straddle $v_k$. The [exact rank comparison](../../ParticleBandBridge.lean)
$$
q_k<a\quad\Longleftrightarrow\quad U_k(a)\ge v_k
$$
gives $r_N-As_N\le q_k<r_N+As_N$. [`band_window`](../../ParticleBandCutoff.lean) pays for these two events once for the whole window. No conditioning on $K$ is needed.

For the fraction $F_K(a)$ strictly below $a$, [`band_fraction`](../../ParticleBandFraction.lean) proves the simultaneous comparison
$$
\sup_{a\in\mathbb R}
\left|\sqrt{Nr_N}(1-F_K(a))-\left(\frac{r_N-U_K(a)}{s_N}\right)_+\right|
\xrightarrow{\Pr}0 .
$$
Here the supremum estimate uses outer probability. Its pathwise bound is $2|v_K-r_N|/s_N$. Equality with the level contributes to $1-F_K(a)$. At $a=r_N+D s_N$ with fixed real $D$, [the scaled fraction is tight](../../ParticleBandLayers.lean).

## Why the exact centre matters

Put $p=2b/d$ and $c_M=$ `meshPeakCoefficient M x` at the peak $x$ with $V(x)=0$. The [integrated peak expansion](../../ParticleBandShift.lean) gives
$$
\frac{r_N-Z\delta_N/(1+\delta_N)}{r_N^{1+p}}\longrightarrow \frac{c_M}{1+p}.
$$
For $p<1$ the same formula holds with $Z\delta_N$ in the numerator. If $N\delta_N^{1+2p}\to\rho<\infty$, the latter displacement divided by $s_N$ tends to $c_M\sqrt{\rho Z^{1+2p}}/(1+p)$. If $p<1$ and $N\delta_N^{1+2p}\to\infty$, [`band_physical_shift_large`](../../ParticleBandShiftLaw.lean) gives $(q_K-Z\delta_N)/s_N\to+\infty$ in probability. One explicit family is $\delta_N=N^{-\alpha}$ with $0<\alpha<1/(1+2p)$.

## Visits and live absence

Write $z$ for the mass rank, $\pi$ for the prior, $p_\pi$ for its density and $g_\Sigma$ for the Gaussian proposal density. Define
$$
B_N(D)=N\pi(D)L_N,\qquad \lambda=Tg_\Sigma(0)/p_\pi(x).
$$
[`bandAvoid` and `bandAbsent`](../../ParticleBandEvents.lean) are probabilities of no visit through $K$ and no live member at $K$, respectively. For deterministic Borel sets $D\subset\{z<2r_N\}$, [`gaussian_band_avoid`](../../ParticleBandAvoid.lean) gives
$$
\Pr(\text{no visit to }D\text{ through }K)=e^{-\lambda B_N(D)}+o(1).
$$
The absolute error is uniform over this class. The budget can oscillate or diverge.

Take $w_N\to\infty$ with $w_Ns_N/r_N\to0$, for example [$(Nr_N)^{1/4}$](../../ParticleBandGeometry.lean). Write $D_\pm=D\cap\{z<r_N\pm w_Ns_N\}$ and $D_0=D\cap\{z<r_N\}$. For **every** $\varepsilon>0$, eventually **every** deterministic Borel $D$ satisfies [`gaussian_band_miss`](../../ParticleBandLaw.lean)
$$
e^{-\lambda B_N(D_+)}-\varepsilon
\ \le\ \Pr(\text{no live member of }D\text{ at }K)\
\le\ e^{-\lambda B_N(D_-)}+\varepsilon .
$$
A visit strictly below the inner level persists if $q_K$ reaches or exceeds that level. All live members lie below the outer level if $q_K$ is strictly smaller. [`band_compare`](../../ParticleBandCompare.lean) proves both comparisons on each row with the corresponding tail probabilities.

* [`band_mode`](../../ParticleBandBounds.lean) gives likely presence if $B_N(D_-)\to\infty$ and requires $B_N(D_+)\to\infty$ for likely presence.
* If $B_N(D_+)-B_N(D_-)\to0$, [`gaussian_band_clear` and `gaussian_band_clear_iff`](../../ParticleBandClear.lean) give live absence $e^{-\lambda B_N(D_0)}+o(1)$ and likely presence exactly when $B_N(D_0)\to\infty$. This uses $|e^{-\lambda u}-e^{-\lambda v}|\le\lambda |u-v|$ on nonnegative budgets.
* [`gaussian_band_strips`](../../ParticleBandExample.lean) takes half-open strips beginning at $r_N\pm w_Ns_N$, each of length $\tau/(NL_N)$ for $\tau>0$. Both eventually have budget exactly $\tau$. Both no-visit probabilities tend to $e^{-\lambda\tau}$. Live absence tends to $e^{-\lambda\tau}$ on the inner strip and to one on the outer strip. The inner strip fits below $r_N-w_Ns_N/2$.

## Proof of the exponential estimate

1. Assume $B_N(D_N)\to\tau<\infty$. Then $N\pi(D_N)\to0$, so visits through [any fixed number of sweeps](../../ParticleBandPrefix.lean) have vanishing probability. At $k=\lfloor N(L_N-1)\rfloor$ the maximum is still [at least $2r_N$ with high probability](../../ParticleBandPreCut.lean). The assigned weight there is at least $e\delta_N$, while $2r_N/\delta_N\to2Z\le2$.
2. For each $\epsilon>0$ choose a small fixed upper rank $b$. While $2r_N\le q_i\le b$ before a visit, the [conditional entrance probability](../../ParticleBandHazard.lean) differs from $\lambda\pi(D_N)$ by at most $\epsilon\pi(D_N)$. The [walk estimate](../../ParticleBandKernel.lean) controls all $T$ attempts. [Conditioning](../../ParticleBandSurvivalStep.lean) includes the fresh order, before choosing the survivor and attempts. Every tied survivor remains eligible.
3. Start at $j=NJ$ with fixed $J$ large enough to make $q_j>b$ unlikely. On an event $E$ known by this deletion order, [`band_survival_prefix`](../../ParticleBandSurvival.lean) compares joint avoidance to $\Pr(E)(1-\lambda\pi(D_N))^{k-j}$. Its error is at most
$$
(k-j)\epsilon\pi(D_N)\Pr(E)+\Pr(q_j>b)+
\Pr(\text{visit by }j)+\Pr(q_k<2r_N).
$$
Monotonicity charges a lower exit only once, including an exit on the same birth as an entry. [`band_pre_prefix`](../../ParticleBandFirst.lean) takes the geometric limit.
4. Eventually $k\le K$ on every stream. With high probability at most $O(N)$ further births occur. [The first-visit bound](../../ParticleBandArrival.lean) pays $O(N\pi(D_N))$ for this interval. [`band_pre_transfer`](../../ParticleBandTransfer.lean) retains any companion event.
5. For $B_N(D_N)\to\infty$, [`band_large`](../../ParticleBandLarge.lean) uses the earlier stop at $8\delta_N$ and the interior presence criterion. [`band_uniform`](../../ParticleBandUniform.lean) extracts a finite or divergent subsequence from any failure of uniformity. [Rank cuts](../../ParticleBandFill.lean) supply admissible sets on omitted rows so the sequential limits apply.

## Joint probabilities with evidence

At a finite limiting budget the no-visit limit factors against any [`FinePrefix`](../../ParticleFineEntrance.lean) event whose probability converges. Such events admit approximation in symmetric difference on fixed time prefixes. [`band_inside_joint`](../../ParticleBandInside.lean) carries the conclusion to live absence for targets eventually inside the strict inner level. In particular, for each real $u$, [`gaussian_band_absent_evidence`](../../ParticleBandEvidence.lean) gives
$$
\Pr(\text{live absence},\ \sqrt N(\text{normalizedRemainder}-Z)<u)
\longrightarrow e^{-\lambda\tau}\Pr(G_Z<u),\qquad G_Z\sim N(0,V_\infty).
$$
[`gaussian_band_visit_evidence`](../../ParticleBandEvidence.lean) gives the no-visit version throughout $\{z<2r_N\}$. Both statistics use the same strict stop.

## Inside the band

Fix the peak $x_*$ with $V(x_*)=0$. For a walk starting at $x_*$, let $h(s)$ be the probability of rejecting all $T$ proposals at cutoff $e^{-s}$. In Lean this is `rareHolding M s x`. Define
$$
g(s)=\exp\!\left(-\int_s^\infty(1-h(u))\,du\right),\qquad
C_M=g(0)^2+\int_0^\infty e^{-s}g(s)^2\,ds.
$$
The Gaussian acceptance bound gives $1-h(s)=O(e^{-s})$, so $g(0)>0$. The initial sample contributes $g(0)^2$ and the births contribute the integral. [`rareCoefficient_mem_Ioo`](../../ParticleE2Bounds.lean) proves $0<C_M<2$.

For $G\sim\mathcal N(0,C_M)$, the [fluctuation theorems](../../ParticleBandFluctuation.lean) give
$$
\frac{a_N-U_K(a_N)}{s_N}\ \Rightarrow\ G
\quad\text{for deterministic }a_N/r_N\to1,\qquad
\frac{q_K-r_N}{s_N}\ \Rightarrow\ G.
$$
Use `gaussian_band_deficit` for the first statement, `gaussian_band_test` for $a_N=r_N+D s_N$ with any fixed real $D$, and `gaussian_band_cutoff` for the second. The [joint law](#one-gaussian-draw-for-the-whole-band) identifies the same Gaussian draw in every coordinate. The [earlier E2 limit](../../ParticleE2.lean) takes $N\to\infty$ at a fixed log-mass threshold $b$ before sending $b\to\infty$. Here the threshold changes with the row, and $N\delta_N$ can diverge arbitrarily slowly. The [moment proof](#actual-second-moments-at-the-strict-hit) allows the same sequences.

### Predicting a rare birth

First take a fixed integer $J$ and any deterministic $a=a_N\to0$ with $Na\to\infty$. Write $L_i$ for the fraction of live labels strictly below $a$ after $i$ events, $v_i=e^{-i/N}$, $h_i=h(i/N)$ and $P_i$ for the probability of a birth below $a$ at event $i+1$ conditional on its deletion history. That history includes the fresh order. The seed is uniform over all $N-1$ surviving labels, including every surviving tie. The crucial [prediction estimate](../../ParticleBandDrift.lean) is
$$
\sum_{i<NJ}\mathbb E|E_i|=o(\sqrt{Na}),\qquad
E_i=P_i-\frac a{v_i}-h_i\left(L_i-\frac a{v_i}\right).
$$

1. A [common square-integrable bound](../../ParticleBandDriftRegion.lean) controls $L_i/a$ and the scaled cutoff error on the prefix. Except on an event of probability $O_J(1/N)$, every $q_i$ reaches at least $a$ and $L_i\le\sqrt a$. The [localized recursion](../../ParticleBandDriftPrefix.lean) gives [mean absolute live errors](../../ParticleBandDriftLive.lean) of order $\sqrt{a/N}$ for any deterministic unit mark supported on the strict cut. The mark may vary with $i$ and $N$.
2. [Freeze the kernel](../../ParticleBandDriftFreeze.lean) at $v_i$ and replace the survivor average by the live average. The summed mean absolute error is $O_J(1+\sqrt N\,a)$, negligible after division by $\sqrt{Na}$.
3. For $f=1_{\{z<a\}}$, the frozen kernel applied to $f$ is $h_i f$ plus two terms. The first is the difference between the actual holding probability at the seed and $h_i$, times $f$. Its absolute value is at most $\epsilon f$ eventually by continuity at the peak. The second, from paths with an acceptance, is bounded by a constant times $a$. [Strict-cut invariance](../../ParticleBandDriftSplit.lean) centers both terms at their restricted prior means. Thus their [mean absolute errors](../../ParticleBandDriftRate.lean) cost $O_J(\epsilon\sqrt{a/N}+a/\sqrt N)$ per event. Centering the holding difference before bounding it is essential when $Na$ grows quickly.

### Propagating the fluctuations

Set $X_i=N(L_i-a/v_i)$ and let $\xi_{i+1}$ be the birth indicator minus $P_i$. While $q_i\ge a$ the deleted indicator is zero, including when $q_i=a$. The [exact recursion](../../ParticleBandLinear.lean) is
$$
X_{i+1}=(1+h_i/N)X_i+\xi_{i+1}+E_i
-\big[N(e^{1/N}-1)-1\big]a/v_i .
$$
Put $R(s)=e^{-s}g(s)$. Since $R'=-hR$, [the one-step error](../../ParticleBandResponseStep.lean) $R((i+1)/N)(1+h_i/N)-R(i/N)$ is uniformly $o_J(1/N)$. Multiply the recursion by the right-endpoint weight and telescope. The mean live error bounds $\sum_{i<NJ}\mathbb E|X_i|$ by $O_J(N\sqrt{Na})$, and the width correction sums to at most $2J$. With probability tending to one $U_{NJ}(a)=e^{-J}L_{NJ}$. Hence [the approximation](../../ParticleBandApprox.lean) is
$$
g(J)\frac{N(a-U_{NJ}(a))}{\sqrt{Na}}
=-\frac{R(0)X_0+\sum_{i<NJ}R((i+1)/N)\xi_{i+1}}{\sqrt{Na}}
+o_{\Pr}(1).
$$

[The conditional characteristic function estimate](../../ParticleBandArrayTaylor.lean) bounds the cubic remainder by the maximum scaled jump times the conditional second moment, with a constant depending on the Fourier argument. The [variance comparison](../../ParticleBandErrors.lean) needs only $\sum_i\mathbb E|P_i-a/v_i|=o(Na)$. The [finite row calculation](../../ParticleBandArrayRow.lean) includes the $N$ independent initial labels. The [triangular array theorem](../../ParticleBandArray.lean) and [right-endpoint sum](../../ParticleBandVariance.lean) give the [fixed-prefix Gaussian law](../../ParticleBandFluctuation.lean) with variance
$$
R(0)^2+\lim_{N\to\infty}\frac1N\sum_{i<NJ}\frac{R((i+1)/N)^2}{v_i}
=g(0)^2+\int_0^J e^{-s}g(s)^2\,ds.
$$

### Removing the fixed prefix

For each $\epsilon,\eta>0$, for all sufficiently large integers $J$ and then all sufficiently large $N$, [`band_late_increment`](../../ParticleBandTail.lean) gives, for every deterministic $0<a\le2r_N$,
$$
\Pr\!\left(\exists k\ge NJ,\ |U_k(a)-U_{NJ}(a)|\ge\epsilon s_N\right)\le\eta.
$$
The probability bound is uniform in the choice of level. The exceptional set may depend on that level.

To see the decay, put $v=e^{-J}$, $u=\sqrt{v r_N}$ and $b=3r_N/u$. With high probability $U_i(a)<3r_N$ for all $i$. While $v_i>u$, the [rank comparison](../../ParticleBandTailRegion.lean) gives $q_i\ge a$ and $L_i\le b$. For the drift from $v$ down to $u$, [the sharper bound](../../ParticleBandTailDrift.lean) uses this small fraction and $vb=3u$. From the first weight at most $u$ onward the unrestricted drift bound suffices. The [discounted noise](../../ParticleLateSmallNoise.lean) costs $O(\sqrt{v(a+1/N)})$ on the root-$N$ scale. The [combined localized bound](../../ParticleBandTailScale.lean) on that scale is $O(u)$, which costs $O(e^{-J/2})$ in units of $s_N$. A [deterministic truncation](../../ParticleBandTailBound.lean) extends the bound to all later indices.

Eventually $K\ge NJ$ on every stream. For $a_N/r_N\to1$ the damping and normalization factor $g(J)/\sqrt{a_N/r_N}$ approaches one in the two limits. [Tightness of the prefix total](../../ParticleBandTotal.lean) and the late bound give [approximation in probability](../../ParticleBandPass.lean). [Characteristic functions](../../ParticleBandTransferCLT.lean) pass to the limit as the prefix variance tends to $C_M$.

### Inverting the strict tests

For $a_N=r_N+D s_N$, on every stream,
$$
\frac{q_K-r_N}{s_N}<D
\quad\Longleftrightarrow\quad
\frac{a_N-U_K(a_N)}{s_N}+\frac{v_K-r_N}{s_N}\le D.
$$
The [assigned weight error](../../ParticleBandWeight.lean) vanishes and the same atomless limit works for every fixed $D$, so [`band_cutoff_of_tests`](../../ParticleBandInvert.lean) gives the cutoff law. [`gaussian_band_layer`](../../ParticleBandFluctuation.lean) and the [positive-part comparison](../../ParticleBandLayerLimit.lean) give
$$
\sqrt{Nr_N}\,(1-F_K(a_N))\Rightarrow (G-D)_+.
$$

### One Gaussian draw for the whole band

Write $Q_N=(q_K-r_N)/s_N$, $H_N(a)=(a-U_K(a))/s_N$ and $X_N(D)=H_N(r_N+D s_N)$. Write $Y_N(D)=\sqrt{Nr_N}\,(1-F_K(r_N+D s_N))$, counting every live rank at or above the level. In [Lean](../../ParticleBandShared.lean) the four variables are `bandMax`, `bandDeficit`, `bandAt` and `bandLayer`.

For any finite family of deterministic levels with $a_{i,N}/r_N\to1$ and any finite list of real offsets $D_j$, [`gaussian_band_joint_layers`](../../ParticleBandJoint.lean) proves
$$
\left(Q_N,\ (H_N(a_{i,N}))_i,\ (Y_N(D_j))_j\right)
\ \Rightarrow\
\left(G,\ (G)_i,\ ((G-D_j)_+)_j\right).
$$
One draw $G\sim\mathcal N(0,C_M)$ supplies every coordinate. Use `gaussian_band_joint` for the maximum and deficits alone, or `gaussian_band_offsets` for fixed offsets. The lists can be empty, unordered or repeated.

**Comparing two levels.** Fix $J$ and compare $a=a_N$ with $b=r_N$ on the same row. Use the [prefix approximation](../../ParticleBandNear.lean) at each level, multiplying the source at $a$ by $\sqrt{a/b}$ to give both sources denominator $\sqrt{Nb}$. Tightness justifies changing this factor on the stopped deficit because $a/b\to1$. Only the strip between the two levels contributes to the source difference.

* The [initial difference](../../ParticleBandInitialGap.lean) before division has second moment at most $N|a-b|$. The squared indicator difference integrates to the strip mass, and centering can only reduce the variance.
* For [the births](../../ParticleBandBirthGap.lean), condition on the population and the fresh deletion order. Use the very same newborn in the two indicators. The conditional variance of their difference is at most $|P_i(a)-P_i(b)|$. The coefficients have magnitude at most one, and distinct innovations are orthogonal. The sum of the expected bounds is $o(Nb)$ by [comparison with the two deterministic predictors](../../ParticleBandPredictGap.lean). The deterministic part after division by $Nb$ costs at most $J e^J |a/b-1|$.

Thus the [difference of the normalized sources](../../ParticleBandSourceGap.lean) vanishes in probability at fixed $J$. The two prefix approximations give $H_N(a_N)-X_N(0)\to0$ in probability by choosing $J$ large first and then taking $N$ large. No simultaneous late estimate over an uncountable family of levels is needed.

**From a finite grid to the observed maximum.** Monotonicity of $U_K$ gives
$$
X_N(E)-X_N(D)\le E-D\quad(D\le E).
$$
[Bracketing on a finite grid](../../ParticleBandCompact.lean) controls each offset from both sides. Hence $X_N(D)-X_N(0)$ tends to zero uniformly on each compact interval in outer probability. Put $W_N=(v_K-r_N)/s_N$. Apply the exact strict inversion at $Q_N$ and $Q_N+\epsilon/4$ to get
$$
Q_N<X_N(Q_N)+W_N,\qquad
X_N(Q_N+\epsilon/4)+W_N\le Q_N+\epsilon/4.
$$
Tightness puts both random arguments in a fixed compact interval with arbitrarily high probability. Since $W_N\to0$ in probability, [`band_zero_max`](../../ParticleBandAgreement.lean) gives $X_N(0)-Q_N\to0$ in probability. The strict inequality on the left holds even when several survivors occupy the maximum.

**Uniform conclusions.** For each $B\ge0$ and $\epsilon>0$ the following two outer probabilities tend to zero.
$$
\Pr^*\!\left(\exists D\in[-B,B],\ |X_N(D)-Q_N|\ge\epsilon\right),\qquad
\Pr^*\!\left(\exists D\in[-B,B],\ |Y_N(D)-(Q_N-D)_+|\ge\epsilon\right).
$$
The first is [`gaussian_band_uniform`](../../ParticleBandAgreement.lean). For [the second](../../ParticleBandProfile.lean) use `band_fraction` and the fact that taking a positive part is 1-Lipschitz. Each exceptional event covers every offset in the interval, including choices from the run. For deterministic $a_N/r_N\to1$, `gaussian_band_deficit_close` gives $H_N(a_N)-Q_N\to0$ in probability even for unbounded offsets. [Slutsky's comparison on row-dependent spaces](../../ParticleBandVector.lean) now gives the stated joint law.

**Recentering at the sample maximum.** Tightness lets us shift the interval by $Q_N$. [`gaussian_band_edge`](../../ParticleBandProfile.lean) gives $Y_N(Q_N+D)=(-D)_++o_{\Pr}(1)$ uniformly in outer probability for $|D|\le B$. At $D=0$ the level is exactly $q_K$. Thus [`gaussian_band_ties`](../../ParticleBandProfile.lean) proves
$$
\sqrt{Nr_N}\,\frac{\#\{\text{live labels at }q_K\}}{N}\ \longrightarrow\ 0
\quad\text{in probability}.
$$
The number of labels tied at the maximum is therefore $o_{\Pr}(1/s_N)$ and may still grow with $N$.

### Actual second moments at the strict hit

For every deterministic level $a_N/r_N\to1$, [the stopped moment theorem](../../ParticleBandMoments.lean) gives
$$
\mathbb E Q_N^2 \longrightarrow C_M,\qquad
\mathbb E H_N(a_N)^2 \longrightarrow C_M,\qquad
\mathbb E\big[(H_N(a_N)-Q_N)^2\big]\longrightarrow0 .
$$
Here $Q_N=(q_K-r_N)/s_N$, $H_N(a)=(a-U_K(a))/s_N$ and $s_N^2=r_N/N$. The expectations use the full law of the original Gaussian row. In particular the mean squared error of the maximum about the exact crossing is asymptotic to $C_M r_N/N$. The deficit has the same asymptotic mean squared error. The scaled means tend to zero and both scaled variances tend to $C_M$. Every mixed second moment among the maximum and a finite list of these deficits also tends to $C_M$.

| Lean call after importing `ParticleExtensions` | Conclusion |
|---|---|
| `gaussian_band_second_moments M hx hδ hd hbig ht ha` | Both actual second moments |
| `gaussian_band_max_moments M hx hδ hd hbig ht` | Mean, second moment and variance of $Q_N$ |
| `gaussian_band_deficit_moments M hx hδ hd hbig ht ha` | Mean, second moment and variance of $H_N(a_N)$ |
| `gaussian_band_agreement_L2 M hx hδ hd hbig ht ha` | Mean squared difference on the same run |
| `gaussian_band_product M hx hδ hd hbig ht ha` | Mixed moment of the maximum and one deficit |
| `gaussian_band_deficit_product M hx hδ hd hbig ht ha hb` | Mixed moment of two deficits |

Open `ParticleReview.Shrinking`. The hypotheses `ha` and `hb` require convergence of the ratio to $r_N$ to one. For the fixed offset $D$ use `band_offset_ratio M hδ hd hbig ht D`. [Public calls](CheckExtensions.lean) include the expanded integrals at the uncapped stop.

**Controlling rare runs.** For each deterministic measurable $|f|\le1$ vanishing at ranks $\ge a$, write $T_i(f)$ for the completed total. With $1/N\le a\le1$, [`gaussian_band_mark_tail`](../../ParticleBandHighTail.lean) gives one model-dependent constant $C$ such that for all $y>0$,
$$
\Pr\!\left(\exists i\ge0,\ \sqrt N\,|T_i(f)-\pi f|\ge y\sqrt a\right)\le C y^{-6}.
$$
The mark can change with the row. Each bound covers every completed index on that row, including the random hit. The exceptional event may depend on the mark.

1. **Discounted noise.** Set $s=\sqrt{a+1/N}$ and $T^*=\sup_i U_i(a)$. The [conditional Bernstein argument](../../ParticleBandHighNoiseBernstein.lean) uses the fresh deletion order and the actual survivor prediction. For the innovation sum with weights $v_{i+1}$, [its predictable variance](../../ParticleBandHighNoiseCov.lean) through any event is at most $N(T^*+2/N+Ca)$. First form the compensated supermartingale using the predictable variances. Only then replace their sum by this pathwise upper bound. With $\theta=1/(4s\sqrt N)$, the [one-sided estimate](../../ParticleBandHighNoiseExcess.lean) bounds the innovation sum divided by $\sqrt N$ by
   $$
   4sV+\frac{T^*+2/N+Ca}{4s},\qquad \Pr(V>u)\le e^{-u}\quad(u>0).
   $$
   For the rank indicator itself the last term contributes at most $T^*/4$ plus $O(s^2)$ to the unscaled total since $s\sqrt N\ge1$. [Absorb that term](../../ParticleBandHighNoiseRank.lean) and use [initial concentration](../../ParticleBandHighNoiseInitial.lean) to get $\|T^*\|_{12}=O(s^2)$. Apply the bound to both signs of $f$ to [control every discounted increment](../../ParticleBandHighNoise.lean) at scale $s$ in $L^{12}$.
2. **Completed totals.** [Jensen's inequality over rank](../../ParticleBandHighArea.lean) retains the length of the interval when bounding the integrated cutoff mismatch. Starting at a sufficiently late fixed horizon makes the [prediction cost](../../ParticleBandHighDrift.lean) contract the previous error bound. [Iterate on each row](../../ParticleBandHighFull.lean) to control $\sqrt N\,|T_i(f)-\pi f|$ for all $i$ by one variable of bounded twelfth moment, for each unit mark.
3. **Recover the factor $\sqrt a$.** Choose $\sqrt a\le\eta\le b$ for a sufficiently small fixed $b$. At the last index $k$ with $v_k>\eta$ require $U_k(a)<\eta^2$. Also require $q_{Nj}\le e^{-1}$ at a fixed late integer time $j$ and $q_{k+1}\le2\eta$. [Failure costs](../../ParticleBandHighRegion.lean) at most
   $$
   \left(\frac{D(a+1/N)}{\eta^2}\right)^{12}
   +2\left(\frac{A}{\sqrt N\,\eta}\right)^{12}.
   $$
   Until $k$ the live fraction in the cut is at most $\eta$ on this event. Use this gain in [the prefix recursion](../../ParticleBandHighPrefix.lean) and [the middle interval](../../ParticleBandHighWindow.lean). After $k$ integrate the rank error only up to $2\eta$. [The resulting majorant](../../ParticleBandHighLocal.lean) for the root-population error over all events has $L^{12}$ norm at most $B\eta$ on the good event. For $y\ge1$ take $\eta=\sqrt{ya}$. Both failure costs and $(B\eta/(y\sqrt a))^{12}$ are $O(y^{-6})$ since $Na\ge1$. When $\sqrt{ya}>b$, the unrestricted bound suffices because $y\sqrt a>b\sqrt y$.

**From totals to the maximum.** The [stopped weight estimate](../../ParticleBandMomentWeight.lean) applies the bound at $a=1$ to likelihood and at $a=(1+2/Z)r_N$ to the local likelihood comparison. Above that latter mass, deviations of the weight from $r_N$ are impossible since $0<v_K\le\delta_N/(1+\delta_N)$. Thus $W_N=(v_K-r_N)/s_N$ has a sixth-power tail uniformly for large $N$. So does [each deficit](../../ParticleBandMomentDeficit.lean) at levels in $[0,2r_N]$.

For $y\ge4$, on $|W_N|<y/4$ the event $|Q_N|\ge y$ forces a total error of at least $ys_N/4$ at one of $r_N\pm ys_N/2$, by the strict rank comparison. The witnessing level belongs to $[0,1]$. Its indicator is supported in the cut of mass $\min(1,yr_N)$ since $s_N\le r_N$ eventually. The deviation in the small-cut bound is therefore at least $\sqrt y/4$. This gives [the cubic tail](../../ParticleBandMomentMax.lean) $\Pr(|Q_N|\ge y)\le C' y^{-3}$ even for offsets growing faster than $\sqrt{Nr_N}$.

**Passing to moments.** For either coordinate $X$ the cubic bound makes the error in replacing $X^2$ by $\min(X^2,R^2)$ at most $8C'/R$ in expectation for $R\ge1$, after enlarging $C'$ if necessary. [Apply weak convergence to the bounded continuous test](../../ParticleBandMomentTransfer.lean), then let $R$ grow. The same bound with a changed constant applies to the difference. [Agreement in probability and polarization](../../ParticleBandMomentProduct.lean) yield the quadratic agreement and the mixed second moments.

### Thin strips

Let $F(D)=\Pr(G<D)$ and $b_N=a_N+\tau/(NL_N)$ with $\tau>0$. [`gaussian_band_strip`](../../ParticleBandStripLimit.lean) proves
$$
\Pr(\text{no live rank in }[a_N,b_N)\text{ at }K)
\longrightarrow F(D)+e^{-\lambda\tau}(1-F(D)).
$$
[`gaussian_band_prefix`](../../ParticleBandStripLimit.lean) approximates $\{q_K<a_N\}$ by a weak inequality on the same total at $NJ$. The [symmetric difference](../../ParticleBandClearPrefix.lean) is controlled by the late increment, the assigned weight error and the probability of a small interval around $D$. The Gaussian limit makes the last probability arbitrarily small.

Write $Z_N$ for no visit to the strip and $E_N(y)=\{q_K<y\}$. [Pathwise inclusion](../../ParticleBandThin.lean) places live absence between $E_N(a_N)\cup Z_N$ and $E_N(b_N)\cup Z_N$. The [clearance probabilities](../../ParticleBandOffset.lean) have the same limit since $(b_N-a_N)/s_N\to0$. [The entrance law](../../ParticleBandStrip.lean) needs only the prefix approximation at the lower edge.
