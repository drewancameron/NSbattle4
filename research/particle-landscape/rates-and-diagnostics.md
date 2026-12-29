# Finite-population error and single-run diagnostics

22 December 2026 · [Restart priorities](next-session.md#next-goals) · [G4](pairs.md) · [G3](inference.md)

## What the mirror pilot can tell us

The [split histogram](pairs.cpp) counts descendants using the actual victim and seed labels. Its unit-mark bins have **no fitted live means**. Their discrepancies test a finite-population ancestry prediction. The [G3 variance pilot](pilot.csv) involves a different statistic. Keep its plug-in error separate.

Sum the four mirror quarter means in [pairs.csv](pairs.csv) at $t=\log 2$. Write $m_N$ for that sum, $F(t)$ for the limiting total in [the reflection calculation](splitting.md#a-a-reversible-move-below-the-poisson-variance) including the extra $t$ for related pairs, and $d_N=m_N-F(t)$. Here $F(t)=1.2583333$ to seven decimal places.

| $N$ | $m_N$ | $d_N$ | $\sqrt N d_N$ | $\sqrt N[m_N-F(\lfloor Nt\rfloor/N)]$ |
|---:|---:|---:|---:|---:|
| 64 | 1.344114 | 0.085781 | 0.686 | 0.742 |
| 256 | 1.304084 | 0.045751 | 0.732 | 0.766 |
| 1,024 | 1.280837 | 0.022504 | 0.720 | 0.750 |

**A leading $N^{-1/2}$ correction is plausible.** The last column checks sensitivity to grid rounding using `pairIntegral`. Three populations cannot identify the limiting intercept. If both the bias and the across-run standard deviation fall like $N^{-1/2}$, the discrepancy in Monte Carlo standard errors can stay large at a fixed replicate count. The four quarters share trajectories. Their separate standard errors do not give the standard error of the sum without cross-covariances.

## Held-out mirror check

**At $\log 2$ the larger population favors a leading $1/\sqrt N$ correction.** This is a finite-population experiment with unit marks. It provides no rate theorem for G4 or for an estimated mean. [The sampler](split_rates.cpp) retains all ties at each maximum and uses an exactly involutive dyadic reflection. At each terminal level it checks reverse merges against four separate forward resets, including the entire vector of descendant counts. All checks passed.

We used 10,000 independent replicates per mechanism and population. Each path contributes three levels, $0.4,0.625,\log 2$. Those observations and the four bins within each are dependent. [The archive](split_runs.csv.gz) stores integer counts and totals for each replicate, with level codes 0, 1, 2 in that order. Divide by $N-1$. The [summary](split_summary.csv) uses each run’s four-bin total at the given level for standard errors and retains the within-level quarter covariance, bias, SD, RMSE and predictions on both grids. At $\log 2$ the new mirror data give

| $N$ | Mean | MC error | $\sqrt N$ difference | $\sqrt N$ difference after flooring |
|---:|---:|---:|---:|---:|
| 64 | 1.346565 | 0.003303 | 0.706 | 0.762 |
| 256 | 1.304362 | 0.001645 | 0.736 | 0.771 |
| 1,024 | 1.279761 | 0.000813 | 0.686 | 0.716 |
| 4,096 | 1.269670 | 0.000405 | 0.726 | 0.728 |
| 16,384 | 1.263702 | 0.000202 | 0.687 | 0.692 |

![Mirror differences after flooring scaled by square root of population with pointwise Monte Carlo intervals](split_rates.svg)

Whiskers are 1.96 MC errors. At $N=16384$ the four nominal quarter biases were 0.00154, 0.00112, 0.00133 and 0.00138. A total difference of about 27 MC errors can coexist with a vanishing error in population size.

**Independent integral check.** Under the [mirror orbit calculation](splitting.md#a-a-reversible-move-below-the-poisson-variance) write $\delta=t-s$ and $u$ for the lag to the worse partner's exit. On the pair the two responses are $e^{\delta-u}(\sinh u,\cosh u)$. Integrating the parent–child products directly gives
$$
d(\delta)=2\left[(2e^{-\delta}-1)e^{2\delta}
 +2\int_0^\delta e^{-u}e^{2(\delta-u)}\sinh u\cosh u\,du\right].
$$
[Independent quadrature](split_rates.py) of this expression agreed at every nominal bin edge to $2\times10^{-14}$ with $F(u)=3(e^u-1)-0.6(e^{2u}-1)-(e^{-3u}-1)/15$. [`mirrorSplit_uniform`](../../ParticleMirrorProfile.lean) proves this limit for the last $u$ units simultaneously for all $0\le u\le t$ at each fixed $0\le t\le\log 2$. The [kernel](../../ParticleMirrorKernel.lean) acts on the original physical rows.

**Held-out predictions.** The [regressions](split_fits.csv) use inverse estimated MC variances as weights on the first four populations. They fit $m_N=\theta+cN^{-p}$ with $\theta$ fixed at $F(t)$ or estimated. For grid sensitivity subtract $F(\lfloor Nt\rfloor/N)-F(t)$ from every total mean, and for bin comparisons evaluate differences of $F$ at the two remaining durations on the floored grid. Hold-out residuals below divide observed minus predicted by the combined training-prediction and hold-out standard error, treating weights as fixed. Coefficient errors describe Monte Carlo uncertainty under the indicated model.

| Grid and power at $\log 2$ | Free $\theta$ ± MC error | Free residual | Fixed residual |
|---|---:|---:|---:|
| Nominal, $1/2$ | 1.258446 ± 0.000608 | −0.56 | −0.90 |
| Nominal, $1$ | 1.269787 ± 0.000380 | −15.11 | 24.05 |
| Adjusted, $1/2$ | 1.257599 ± 0.000608 | 0.31 | −1.77 |
| Adjusted, $1$ | 1.269822 ± 0.000380 | −15.17 | 24.10 |

The last two CSV columns use the two-population estimate $(4^p m_{16384}-m_{4096})/(4^p-1)$ and its MC error for each power. These estimates include the held-out observation. At $p=1/2$ the cancellation $2m_{16384}-m_{4096}$ gives $1.257734\pm0.000572$ on the nominal grid, compatible with 1.258333. Copying at the same time gives $1.999752\pm0.000279$ at $N=16384$ against 2. At $t=0.4$ the grid-adjusted, free-intercept $1/N$ fit had training weighted residual sum of squares 0.32 and hold-out residual 0.15. At $0.625$ neither pure power described the training data well (51.17 for $1/\sqrt N$, 12.72 for $1/N$, each with two residual degrees of freedom). The two interior scaled differences at $N=16384$ were −0.003 and −0.043 after flooring. The [next experiment](#shrinking-window-at-log-2) uses the shrinking window $t=\log 2-x/\sqrt N$ at several fixed $x$. No universal correction follows from this screen.

~~~sh
c++ -O3 -std=c++17 research/particle-landscape/split_rates.cpp -o /tmp/ns-split-rates
/tmp/ns-split-rates | gzip -n > research/particle-landscape/split_runs.csv.gz
python3 research/particle-landscape/split_rates.py
python3 -m numerical.genealogy_figures
~~~

The C++ standard library can change the integer draws. The summaries and figure can be rebuilt directly from the saved archive and [Gaussian calibration](../../numerical/genealogy_calibration.csv).

## Shrinking window at log 2

**The mean discrepancy is largest at the boundary.** The paired difference between the boundary and four window units earlier was $0.8015\pm0.0138$ on a fresh population of 65,536. A calculation using the change in slope and a Gaussian clearance error predicts 0.7743. The difference is 1.98 Monte Carlo standard errors. The prediction based on the limiting slopes accounts for most of the paired difference. These data do not establish the limiting rate. The experiment concerns ordered related pairs with unit marks.

### Where the slope changes

Put $B=\log 2$, $a=e^{-t}$ and $\ell=-\log(1-a)$. [Lean proves the left formula](../../ParticleMirrorWindow.lean) using the [physical orbit responses](../../ParticleMirrorResponse.lean), including $F(B)=151/120$. For $t>B$ the paired interval changes. If $s<\ell$, the unpaired good ranks have length $1-e^{-s}$ and the worse ranks with a good partner range from $1-a$ to $e^{-s}$. Pairs with both ranks outside the terminal set contribute zero. Divide the rank lengths by the current mass $e^{-s}$. Writing $\delta=t-s$, the [split density](../../ParticleMirrorDensity.lean) at these times is
$$
d_+(s,t)=2\left[(e^s-1)e^{2\delta}
    +2\int_0^{\ell-s} e^{-u} e^{2(\delta-u)}\sinh u\cosh u\,du\right].
$$
For $\ell<s<t$, each terminally good rank can only copy and the density is $2e^{t-s}$. Call the sum of the two integrals over $s$ the right formula $F_+(t)$. [Lean proves](../../ParticleMirrorRight.lean) $F_+(B)=F(B)$ and $(F_+-F)'(B)=31/12$ for the scalar continuations. The first interval contributes the entire slope gap. Its density difference has derivative $2(e^{B-s}+e^{-3(B-s)})$ at $B$. Numerical integration of this derivative over the four limiting quarters gives candidate slopes 0.69323, 0.63071, 0.61071 and 0.64868. [`mirrorPairLimit_slopes`](../../ParticleMirrorWindow.lean) proves both one-sided derivatives of the total for the physical schedule after taking the population limit. It gives no rate in a shrinking window.

### Paired test on the original event grid

For each path let $J$ be the first completed index with maximum rank strictly below $1/2$. At $t_x=B-x/\sqrt N$ put $k_x=\lfloor Nt_x\rfloor$, $x_g=\sqrt N(B-k_x/N)$, and use
$$
 Y_x=\sqrt N\{m_x-F(k_x/N)\},\qquad P_x=(k_x-J)_+/\sqrt N.
$$
Here $m_x$ is the path's ordered pair count divided by $N-1$. The [sampler](split_rates.cpp) counts pre-event maxima below one-half, so $P_x$ is observed even on paths still above the threshold at the last level. We used $x=4,3,2,1.5,1,0.75,0.5,0.25,0$ in that order on every path. The table uses one MC standard error. We compute the standardized discrepancies before rounding, using whole-run differences $\Delta Y_x=Y_x-Y_4$ and $\Delta P_x=P_x-P_4$.

**Hypothesis.** If random displacement of the change of regime accounts for the first-order bias, the mean of $\Delta Y_x$ should be close to $(31/12)\mathbb E\Delta P_x$. A separate prediction replaces $\sqrt N(J/N-B)$ by a centred normal with variance $\sigma^2=151/120-B$, the [limiting scaled clearance-time variance](../../ParticleMirrorUncappedVariance.lean) at $B$. It uses
$$
  g(z)=\sigma\phi(z/\sigma)-z\Phi(-z/\sigma),\qquad
  (31/12)\{g(x_g)-g(4_g)\},
$$
where $\phi,\Phi$ are the standard normal density and CDF and $4_g$ denotes the grid distance at $x=4$. No parameter is fitted. At the nominal boundary the unpaired prediction is $(31/12)\sigma/\sqrt{2\pi}=0.774794$. A finite-row expansion would need a local comparison through the random change of regime and sufficient control to pass to expectations.

| $N$ | Paths | Mean $\Delta Y_0$ ± MC error | Gaussian prediction | Mean $\Delta Y_0-(31/12)\Delta P_0$ ± MC error |
|---:|---:|---:|---:|---:|
| 256 | 20,000 | 0.7410 ± 0.0171 | 0.7394 | −0.0165 ± 0.0155 |
| 1,024 | 20,000 | 0.7496 ± 0.0150 | 0.7436 | 0.0075 ± 0.0128 |
| 4,096 | 20,000 | 0.7941 ± 0.0127 | 0.7722 | 0.0121 ± 0.0098 |
| 16,384 | 20,000 | 0.7619 ± 0.0108 | 0.7695 | 0.0013 ± 0.0073 |
| 65,536 held out | 10,000 | 0.8015 ± 0.0138 | 0.7743 | 0.0140 ± 0.0074 |

![Paired mirror discrepancy and residual after subtracting the observed time spent copying](split_window.svg)

Whiskers show 1.96 pointwise MC errors. Symbols are offset horizontally. The line joins the held-out Gaussian predictions. At $N=65536$ the **unpaired** means of $Y_x$ were 0.795, 0.310, 0.090 and 0.002 at $x=0,0.5,1,2$. At $x=0$, 50.15% of runs had a post-clearance event. The smaller populations were used to investigate the mechanism. The main comparison on the fresh $N=65536$ paths was $x=0$ against $x=4$.

Of the 0.0272 gap between the observed boundary contrast and the Gaussian prediction, 0.0132 comes from the greater mean time spent copying after clearance than the normal approximation predicts. The remaining 0.0140 is 1.88 MC standard errors above zero, so the pointwise 95% interval includes zero. Across the eight comparisons with $x=4$, the largest absolute standardized residual was 2.06 at $x=0.75$. This maximum is exploratory because the levels share trajectories and the intervals are pointwise.

[Window paths](split_window.csv.gz) · [Fresh paths](split_window_holdout.csv.gz) · [Summary](split_window_summary.csv) · [Covariances](split_window_cov.csv) · [Analysis](split_window.py)

The archives contain integer counts, the replicate, seed, level code in the order above, terminal index and unscaled post-clearance count. The covariance file contains the sample covariance of all 54 coordinates per population, with four bins and their total on the $1/(N-1)$ scale and $P_x$ on the $1/\sqrt N$ scale at each of nine levels. Reverse merges matched the full forward descendant vectors at all four reset times on every path. The analysis checks the integer totals, every paired level and the common clearance time where observed. It reconstructs the standard errors for the scaled, paired and corrected discrepancies in all 225 summary rows from those covariance matrices. Rebuild from the archives with the last two commands. Integer sampling can vary across C++ standard libraries.

~~~sh
c++ -O3 -std=c++17 research/particle-landscape/split_rates.cpp -o /tmp/ns-split-rates
/tmp/ns-split-rates --window | gzip -n > research/particle-landscape/split_window.csv.gz
/tmp/ns-split-rates --holdout | gzip -n > research/particle-landscape/split_window_holdout.csv.gz
python3 -B research/particle-landscape/split_window.py
python3 -m numerical.genealogy_figures
~~~

## Which rates are supported?

- [Du and Guyader, Theorems 3.1 and 3.3 in the author version](https://arxiv.org/pdf/1909.13602#page=12) give $O_p(N^{-1/2})$ for coalescence terms and fitted variance errors at fixed adaptive SMC stages under A1–A2. This controls stochastic order. It does not identify mean bias. [Cérou, Héas and Rousset, preprint, Theorem 3.8 and Corollary 3.9](https://arxiv.org/pdf/2612.13796#page=15) obtain unbiased pair estimators with variance bounded by $C_n/N$ for multinomial SMC with positive bounded weights. Their constant depends on the stage. Here $\lfloor Nt\rfloor$ single replacements occur and selection uses an extreme. Neither rate transfers directly.
- [Fang and Santos, Theorems 2.1 and 3.1](https://arxiv.org/pdf/1404.3763#page=12) motivate checking directional differentiability when a threshold functional changes regime. At $b=\log 2$ the reflection pairs change their overlap with the terminal set. Test for a one-sided first-order term there. This is a hypothesis. A limit for expectations would also require moment control. Avoid assuming the usual bootstrap is valid.
- **Proved mean-substitution rate.** [`familyMeanSubstitution_rate`](../../ParticleG1Rate.lean) is uniform over both times and over choices of marks with fixed envelopes in the sense that the constant works for every such pair. In [G1](../../ParticleFamilyEstimate.lean) isolate just the observed-mean substitution. For bounded marks the product difference is bounded by the sum of each uniform mean error times the other envelope. The multiplier is at most $1+H$. [`live_sup_moment_order_borel`](../../ParticleLiveMoments.lean#L108) therefore gives an $O(N^{-1/2})$ uniform $L^2$ bound for this component. The raw family Gram error needs its own quantitative recursion. For G3 the [G0 rate study](../../numerical/GENEALOGY_RESULTS.md#separating-the-g3-errors) separates the latent Gram, empirical centring, exact widths and the empirical row-variance gap. Its scaled full-fit RMSE varies from 0.089 to 0.092. This is a numerical finding for a single fixture and horizon.

## What to monitor in one run

1. **Which families carry a given error bar?** For a fixed contrast let $s_a$ be its [G3 score](../../ParticleG3Reports.lean) in founder $a$. Log $p_a=s_a^2/\sum_b s_b^2$, $\max_a p_a$ and $1/\sum_a p_a^2$. Flag zero denominator separately. These quantify concentration of the fitted variance, distinct from surviving founder counts. **[Proved lemma](../../ParticleG3Concentration.lean).** For fixed contrasts of capped strict reports and completed totals with positive limiting variance, $\sum p_a^2=O_p(1/N)$. The [score envelope](../../ParticleG3Modulus.lean#L39) and [fourth family moment](../../ParticleFamilyMoments.lean#L154) give $\sum s_a^4=O_p(N)$, while [consistency](../../ParticleG3Inference.lean#L80) gives $N^{-1}\sum s_a^2\to V>0$ in probability. This supplies no universal finite-row alarm cutoff.
2. **Separate ancestry, movement and position.** Track live founder counts, largest share and reset profiles alongside exact copies, ties, successful moves, insertion ranks and parent–child distances. [Olsson and Douc, Theorem 6](https://arxiv.org/pdf/1701.01001#page=12) control truncation bias in the lag under filtering assumptions. [Mastrototaro and Olsson’s ALVar](https://doi.org/10.1007/s11222-023-10243-1) monitors ancestral depletion. Use lag profiles diagnostically here. Truncating ancestry changes the G4 target. [Fowlie et al.](https://arxiv.org/pdf/2006.03371#page=3) use insertion ranks under ideal sampling. [Buchner](https://doi.org/10.3390/universe12110342) scales jumps by neighbouring distances. [Talbot and Prathaban, preprint](https://arxiv.org/pdf/2612.23250#page=12) give a dependence test under specific positivity, score and control assumptions. See [the scope checks](genealogy.md#what-a-practitioner-actually-observes). Finite-step dependence is expected here.
3. **Test the parent draw exactly.** After deletion and before drawing the parent, select a survivor group from the observed past, for example the largest family with deterministic tie breaking. Let $p_j$ be its share among all $N-1$ survivors and $I_j$ indicate the chosen parent is in it. By [the uniform survivor-code law](../../ParticleSeed.lean), $E_k=\prod_{j\le k}[1+\lambda_j(I_j-p_j)]$ is a nonnegative mean-one martingale for predictable $|\lambda_j|\le1$. Start at one. Mix positive and negative bets with fixed weights for a two-sided check. [Ville’s inequality, Howard et al., Lemma 1](https://arxiv.org/pdf/1808.03204#page=15) bounds the chance of ever crossing $1/\alpha$ by $\alpha$ under correct sampling. The [Lean martingale and unlimited crossing bound](../../ParticleG3Audit.lean) cover predictable scores in $[0,1]$ and fixed finite mixtures. This check targets parent selection or logging errors only.
4. **[Held-out calibration](../../numerical/GENEALOGY_RESULTS.md#held-out-warnings).** The largest-share flag missed 183 of 194 baseline signed-contrast misses. The parent audit caught 385 of 500 deliberate largest-family biases. [Changing the favored group](../../numerical/GENEALOGY_RESULTS.md#when-the-wrong-group-looks-healthy) exposed its blind spot. The paired G0/G5 study reports alert frequency, coverage with and without each warning, and quiet misses. It includes separate stresses for parent bias, short walks and depletion. All replicates enter unconditional coverage. G2 and G3 conditional-mean scores [coincide algebraically](../../ParticleG3Cut.lean#L40), so agreement there checks code only. No single run can certify coverage or exclude an unseen mode.
