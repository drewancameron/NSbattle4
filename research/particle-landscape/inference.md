# Joint covariance from the seed log

[Research map](README.md) · [Genealogical literature and the simpler estimator](genealogy.md) · [Numerical pilot](pilot.csv)

**G3 is proved in Lean.** Import `ParticleExtensions` and open `ParticleReview`. [`jointGenealogicalCovariance`](../../ParticleG3Covariance.lean) estimates the whole covariance matrix of a finite list of moving cuts and completed marked totals on a single run. Each coordinate has one score per initial family. Their [Gram matrix](../../ParticleG3Matrix.lean) is positive semidefinite on every row. This includes repeated entries, extinct families and singular covariance. Record the chosen seed even when the walk moves. The fit requires no proposal density evaluations.

[`g3Covariance_matrix`](../../ParticleG3Ordinary.lean) connects this fit to the joint sampling law at deterministic observation times. [`jointGenealogicalInference`](../../ParticleG3Inference.lean) handles all four capped strict reports mixed with exact signed totals. Both theorems estimate the limiting covariance and $N$ times the actual row covariance in maximum-entry row $L^2$. The [G2 correction](genealogy.md) remains available for threshold lists using fewer logged arrays.

## Prior art and the target

[Lee & Whiteley, §3](https://doi.org/10.1093/biomet/asy028) and [Du & Guyader, §3](https://doi.org/10.1214/20-AAP1611) supply precedents for genealogical corrections. [Du's thesis, Chapter 3, §§3.3–3.5](https://mgimm.github.io/doc/main.pdf#page=85) also separates the laws of survivors and replacements. His discussion on pp. 82–83 fixes the number of stages for consistency. [Cérou, Héas & Rousset, Theorem 3.8, December 2026 preprint](https://arxiv.org/pdf/2612.13796) suggests propagating pairs of responses. See [the detailed comparison](genealogy.md) for the particle assumptions. A distinct difficulty here is that a surviving particle retains its state, and any one lineage can give birth many times before it is killed. At each replacement the conditional noise includes the *choice of seed*.

Fix a smooth `M`, $N=n+2$, the original `runLaw M.toSamplerData n`, a finite horizon $H\ge0$ and a fixed ordered list of prior-reversible Borel moves. Marks are bounded Borel and may have either sign. The two slots can use different marks, times and kinds. [`g3Target`](../../ParticleG3Matrix.lean) uses the initial covariance of the two responses plus the integrated live covariance through the earlier time. Two cuts give `refreshXiCov` on strict-cut tests. For the original Gaussian walk [`markedGenealogicalCovariance`](../../ParticleG3Covariance.lean) gives, on the total block,

$$
\left\|\sup_{0\le t,u\le H}
\max_{g,h}\left|\widehat K_N(t,g;u,h)-\mathrm{markedLimitCov}(M,t,g,u,h)\right|\right\|_2\longrightarrow0.
$$

The maximum and both time suprema precede integration. The supremum is measurable and its square is integrable on every row. [The Gaussian identification](../../ParticleG3Gaussian.lean) uses [`markedLimitCov_eq_response`](../../MarkedResponse.lean#L70). The [public checks](CheckExtensions.lean) exercise a mixed cut/total entry, the empty list at zero and a repeated threshold in a mixed matrix.

### What to compute

Index initial ancestors by $a\in\{1,\ldots,N\}$. Every newborn inherits the **seed's** ancestor after every possible walk outcome. The dead particle retains its own ancestor in the dead sum. For event $j$ let $d,p$ denote the victim and parent **families**, $n_a^-$ the number of surviving labels in family $a$ (all $N-1$ survivors are counted across families), and $m_j^-(g)$ the pre-birth survivor mean. Write $v_j=e^{-j/N}$, $\Delta_j=v_{j-1}-v_j$, $k=\lfloor Nt\rfloor$, $X_i^j$ for post-event live states and $Y_j^-$ for the deleted state. For unit vectors $e_a$ in family space define
$$
\eta_j=e_p-\frac{n^-}{N-1},\qquad q_k=\mathbf1+\sum_{j=1}^k\eta_j.
$$
[Conditioning](../../ParticleG3Seed.lean) on completed events through $j-1$ and the fresh order at $j$, $\eta_j$ has mean zero. In particular even the first ancestor contributes a coordinate of one to $q_0$.

**Completed total.** Let $A_j^g$ be $N$ times the vector of family contributions to the [exact marked total](../../MarkedCompleted.lean). Define
$$
 A_k^g=N\sum_{j\le k}\Delta_j g(Y_j^-)e_{d_j}
       +v_k\sum_{i=1}^N g(X_i^k)e_{a(i,k)},\qquad
 R_k^g=A_k^g-\bar g_0\mathbf1-\sum_{j\le k}m_j^-(g)(A_j^1-A_{j-1}^1).
$$
Here $a(i,k)$ is the ancestor of live label $i$, and $\bar g_0$ is the initial empirical mean. Use $\widehat K_N(t,g;u,h)=N^{-1}\langle R_{\lfloor Nt\rfloor}^g,R_{\lfloor Nu\rfloor}^h\rangle$. The correction vanishes in aggregate over the $N$ coordinates for each birth. At zero this gives the empirical covariance with divisor $N$. For a constant mark $R$ is identically zero on **every** stream. [`sum_totalScore` and `totalScore_const`](../../ParticleG3Total.lean) prove these cancellations. In general $N^{-1}\sum_a R_k^g$ equals the completed total minus the initial empirical mean. The [time-zero identity](../../ParticleG3Completed.lean) covers both kinds in either slot.

**Moving cut.** Let $F_k^f=\sum_i f(X_i^k)e_{a(i,k)}$. Use
$$
 R_k^{\mathrm{cut},f}=F_k^f-\bar f_k q_k,\qquad
 \bar f_k=N^{-1}\sum_i f(X_i^k).
$$
This estimates the covariance of the **uncorrected** moving-cut fluctuation. For $f=1$, the row statistic is $N^{-1}\sum_a(n_a(k)-q_{k,a})^2$. For conditional means at the hit in [A1](thresholds.md), the same linear combination of cut scores reduces to the family sums of $f-\bar f_k$ exactly. For the unnormalised survival estimate multiply the scores by the fitted survival probability at the hit. At a deterministic event time, the **live** projection instead subtracts the trace times the clock score for $t>0$. Do not use the conditional-mean projection there.

All fits use the same ancestor ordering, with no independent refitting across coordinates. Positive semidefiniteness follows by summing squares. Standard errors use the square root of a fitted **root-$N$ variance** divided by $\sqrt N$. The sign of an *excess* over an ideal clock benchmark is unconstrained.

## Why the controls take this form

With $\Delta A_j^1=A_j^1-A_{j-1}^1$ the exact identity is
$$
 \Delta A_j^1=v_j\eta_j+((N-1)\Delta_j-v_j)
                 \left(e_d-\frac{n^-}{N-1}\right).
$$
[`familyTotal_one_seed` and `familyTotal_one_seed_error`](../../ParticleG3TotalStep.lean) prove the identity and bound the second coefficient in absolute value by $1/N$. Thus its cumulative contribution with bounded multipliers is $O_H(1)$ in $\ell^1$, hence negligible in $\ell^2/\sqrt N$. Using exact unit increments preserves the constant-mark check. Simply subtracting the initial mean misses the future birth centring.

Use $C_s$ for the strict cut operator and $P_s$ for the constrained product at $r_s=e^{-s}$. For a total at $t$ write $w_s=$ `totalCurve S t g s` and $h_s=w_s-r_s g$ on $[0,t]$. For the original walk this is [`markedResponse M g s t`](../../ParticleG3Gaussian.lean). [The supported response equation](../../ParticleG3Response.lean) gives
$$
 h_s=\int_s^t r_v U^+_{s,v}C_v(P_vg-g)\,dv,\qquad
 h_s=\int_s^t C_v(P_v w_v-r_v g)\,dv.
$$
[`totalTail_cell`](../../ParticleG3Response.lean) proves the difference of the second formula across any subinterval, with integrability. In particular $h_t=0$. Since $\mu_v P_v=\mu_v$ and the forcing has zero constrained mean, propagation of a supported test gives $\mu_s h_s=0$, hence $\mu_s w_s=r_s\mu_s g$. For a cut at $t$ use $w_s=U^+_{s,t} C_t f$, $h_s=w_s$, $\mu_s w_s=\mu_t f$. This explains why the total uses the current survivor mean and the cut uses its terminal mean. The NSbattle3 sources are G5.56–61 and the G6 review. Neither contains this estimator.

### Proof of the pair limit

Let $D_{a,k}$ count the founder and all births in its family through event $k$. Lean uses event index $k$ for the step from $k$ to $k+1$ completed replacements. The birth labelled $j=k+1$ below uses the right endpoint $s'=j/N$, and $s=k/N$ is the left endpoint. Let $H_{a,k}(z)$ sum $z$ over those historical occurrences and let $F_a^-(z)$ sum $z$ over the surviving labels at this step.

1. **Construct an auxiliary path.** Start family $a$ at $w_0(X_a^0)-\mu_0w_0$. Until its own terminal index, add
   $$
      e_p\bigl(w_{s'}(Y_j)-\mu_{s'}w_{s'}\bigr)-d_j
   $$
   with newborn $Y_j$. Freeze the path thereafter. The predictable decrement for a [total](../../ParticleG3Decrement.lean) is
   $$
      d_{j,a}=H_{a,k}(h_s-h_{s'})
        +\frac{v_j}{N-1}\left(F_a^-(g)-n_a^-\mu_{s'}g\right).
   $$
   For a [cut](../../ParticleG3CutDrift.lean) use $H_{a,k}(w_s-w_{s'})-\mu_t f\,n_a^-/(N-1)$. Both decrements are bounded in absolute value by a constant times $D_{a,k}/N$.

2. **Cancel the drift with random family weights.** [`totalDecrement_linear`](../../ParticleG3Drift.lean) and [`cutDecrement_weighted_small`](../../ParticleG3CutDrift.lean) allow any weights bounded by $B D_{a,k}$ and measurable after the fresh order but before the seed. The conditional birth law retains the parent family. For totals the [parent comparison](../../ParticleG3Trim.lean) subtracts the survivor mark itself. The [signed cell estimate](../../ParticleG3Cell.lean) compares both terms with the deterministic strict-cut history, summing over cells at each fixed position before weighting by family. The [centred seed term](../../ParticleG3SeedWeight.lean) uses the same filtration. After division by $N$ the accumulated weighted residual is small in mean.

3. **Multiply the two paths.** Use the other trajectory after its predictable decrement, before insertion of the child, as the [weight](../../ParticleG3Path.lean). This works also after the earlier terminal time. The [product recursion](../../ParticleG3Recursion.lean) leaves the common centred birth product minus $\sum_a d_{j,a}d'_{j,a}$ on the overlap. The latter contributes at most a constant times $N^{-2}\sum_a D_{a,\lfloor NH\rfloor}^2$ after summation and normalisation. The [initial and birth products](../../ParticleG3Product.lean) converge in mean to the two terms of the joint covariance.

4. **Return to the recorded scores.** For a [cut](../../ParticleG3CutSlot.lean), replace the strict historical sum by the live sum, allow for the fractional cell, then multiply the terminal mean error by the accumulated seed control. This order avoids treating the terminal mean as predictable. For a [total](../../ParticleG3TotalTerminal.lean), the historical tail cancels up to the fractional cell. The [step comparison](../../ParticleG3TotalStep.lean) bounds the accumulated error for mark envelope $C$ by
   $$
     (4C/N+E_t)(4+2t)D_{a,\lfloor Nt\rfloor},
     \qquad E_t=\sup_{0\le v\le t}|\bar g_{\lfloor Nv\rfloor}-\mu_vg|.
   $$
   Together with the initial mean discrepancy, this suffices [inside products](../../ParticleG3Error.lean) against weights from the later horizon. [`g3PairLLN`](../../ParticleG3Limit.lean) combines the two concrete proofs with the [fixed-pair argument](../../ParticleG3Pair.lean).

5. **Pass to the full time square.** The sum of absolute score changes over families is bounded per event. The [observed modulus](../../ParticleG3Modulus.lean) over $l$ events costs a constant times $\sqrt{l/N}(N^{-1}\sum_a D_{a,\lfloor NH\rfloor}^3)^{1/2}$. The [moment and mesh argument](../../ParticleG3Uniform.lean) first upgrades the fixed-pair limit to row $L^2$, then transfers the modulus to the target and controls the full square. [`UniformPairL2.finite_max`](../../ParticleFamilyEstimate.lean) puts the maximum over all pairs inside the norm.

### Inference and cost

**Capped reports.** [`g3Gram_read`](../../ParticleG3Hit.lean) reads each cut at the actual hit, including a miss at the cap, and each total at its own completed endpoint. [`g3ReportScore`](../../ParticleG3Reports.lean) applies the observed signed coefficients to the unit and marked scores before forming the Gram matrix. For supplied likelihood levels [`g3CovFromLog`](../../ParticleG3Log.lean) takes each threshold's index, kind, mean, family counts, sums and seed control. A total row uses its initial mean, $A_k^g$ and accumulated correction. The proof matches each likelihood level to its true mass $e^{-b}>e^{-H}$. The log formula does not use that mass. [Variance ratios and standard-normal pivots](../../ParticleG3Inference.lean) require positive limiting contrast variance.

**Original Gaussian walk.** At the first uncapped strict stop for fixed $\delta>0$, [`g3StoppedCov_matrix`](../../ParticleG3Stopped.lean) gives convergence in probability in maximum-entry norm for bounded Borel marks. It localises the random index to a fixed interval extending beyond $t_\delta$. [Evidence inference](../../ParticleG3Evidence.lean) uses [the stopped moments](../../EvidenceReportedMoments.lean) to estimate the actual row variance relatively, and gives evidence and observed-log pivots. [The fixed-horizon versions](../../ParticleG3Completed.lean) include zero.

For bounded continuous posterior observables $\phi_i$, use [the score](../../ParticleG3PosteriorScore.lean) $(R^{L\phi_i}-\widehat\theta_i R^L)/\widehat Z$ with all quantities from the same prefix. [The posterior matrix](../../ParticleG3Posterior.lean) is consistent in probability for the limiting covariance at both endpoints. Every contrast nonconstant under the prior has a standard-normal pivot with zero fallback. Moment convergence of the stopped fit and relative consistency for actual stopped posterior variances remain open.

**[Recorded replay](../../numerical/genealogy.py).** [The saved run](../../numerical/evidence.py) now includes the seed slot even on a successful move. Old endpoints do not identify the seed. Write $\Delta A_j^1=(N\Delta_j-v_{j-1})e_d+v_j e_p-\Delta_j n^-$. For a site born at $b$ and deleted at $d$, its contribution to $n^-$ spans exactly $b<j<d$. Take prefix differences of $\Delta_j m^-_j(g)$ on each such interval and aggregate by founder. Use interval lengths for $q$. The array implementation takes $O(N+k)$ work and storage at a fixed number of marks for one final report. [Dense tests](../../numerical/test_genealogy.py) include multiple times, tied seeds, mixed reports, constant scores and posterior contrasts. [Calibration and timing](../../numerical/GENEALOGY_RESULTS.md) include both the fixed horizon and the uncapped strict evidence stop. The separate diagnostic pass scans all live sites at every event.

## A falsification pilot

The self-contained [C++ reference](pilot.cpp) uses dense updates for clarity, checks conservation of both score sums, and writes [these results](pilot.csv). Run from the project root with a C++17 compiler. The random-number stream can differ between standard libraries.

~~~sh
c++ -O3 -std=c++17 research/particle-landscape/pilot.cpp -o /tmp/ns-pilot
/tmp/ns-pilot > /tmp/ns-pilot.csv
~~~

G0 and G5 use the [project fixtures](../../numerical/evidence.py), four Gaussian random-walk MH attempts with covariance $I/8$, $H=1$ and 5,000 runs each per population. G5 uses its own displaced likelihood and correlated Hessian. The independent mirror experiment uses 10,000 runs per population, the [rank-reflection rule](splitting.md), $H=\log 2$, $k=\lfloor NH\rfloor$ and current $-\log q_k$. All ties are sampled uniformly and the parent excludes only the victim. Both evidence and clock on G0 use the same runs. Each cell below reports the sample mean of the Gram fit, empirical $N$ times sample variance, and their paired difference with one estimated Monte Carlo standard error. The latter uses the across-run standard deviation of fit minus scaled centred square divided by the square root of the replicate count. It is an asymptotic Monte Carlo error estimate.

| Quantity | $N$ | Mean fit | Empirical | Difference ± MC error |
|---|---:|---:|---:|---:|
| G0 clock | 64 | 1.2681 | 1.3188 | −0.0506 ± 0.0275 |
| G0 clock | 1,024 | 1.2818 | 1.2692 | 0.0125 ± 0.0255 |
| G0 evidence | 64 | 0.07512 | 0.07772 | −0.00259 ± 0.00161 |
| G0 evidence | 1,024 | 0.07658 | 0.07650 | 0.00007 ± 0.00156 |
| G5 evidence | 64 | 0.08972 | 0.09275 | −0.00304 ± 0.00182 |
| G5 evidence | 1,024 | 0.09131 | 0.08964 | 0.00167 ± 0.00181 |
| Mirror clock | 64 | 0.6337 | 0.7663 | −0.1326 ± 0.0124 |
| Mirror clock | 1,024 | 0.5867 | 0.6010 | −0.0142 ± 0.0086 |

The G0 clock fit approaches the independent [quadrature target near 1.283](../../CLOCK_VARIANCE_EXCESS.md#gaussian-check). The mirror calculation predicts 0.56519 against $\log 2=0.69315$. Its empirical variance at $N=64$ is **above** the ideal value, and at $N=1024$ it is **below** but still about four Monte Carlo errors above the predicted limit. The distinction between an asymptotic covariance and the actual small-row variance matters. The CSV also gives the G1 subtraction fit and its frequency of negative values for clock rows. Those columns are unused zeros for evidence. This pilot tests scalar diagonals at fixed times. It leaves off-diagonal, posterior, stop, long-time and coverage claims untested.
