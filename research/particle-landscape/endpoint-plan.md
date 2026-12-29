# The stopping-time distribution at the population mesh

[Proof review](proof-review.md) · [Proved stopping laws](boundaries.md#the-physical-stopping-time) · [Numerical check](endpoint_pilot.py)

**Proved in Lean, 26 December 2026.** [`mesh_time_exact` and `mesh_time_law`](../../ParticleMeshEndpoint.lean) give the endpoint distribution below. [`mesh_hit_joint`](../../ParticleMeshLaw.lean) gives joint weak convergence of the actual stopped moment and the corrected evidence to a product measure. [Public calls](CheckExtensions.lean) · [Proof record](next-session.md#the-population-mesh)

## Target on the original row

Use `import ParticleExtensions` and `open NestedSampling ParticleReview ParticleReview.Shrinking`. Fix a smooth `Model`, its original Gaussian increments and $T$ attempts. The [likelihood convention](../../Challenge.lean#L93) is $L(x)=\exp(-[V(x)/2]^b)$. Use $N=n+2$, $v_k=e^{-k/N}$, post-replacement labels $X_i(k)$, rank $z(x)=M.\mathrm{mass}(x)$ and $q_k=\max_i z(X_i(k))$. Write $K$ for the first $k\ge1$ at which the live remainder is **strictly** below $\delta_N$ times the dead sum. Equality continues. All copies retain their weight.

Assume $\delta_N>0$ and $N\delta_N\to\rho>0$. This includes $\delta_N=\rho/N$. Use the exact centre throughout. Put $p=2b/d\le1/2$, $Z=\pi L$, $u=\rho Z$ and $m(t)=\mathbb E_\pi[L\mid z<e^{-t}]$. Define
$$
 (1+\delta_N)e^{-t_N}m(t_N)=\delta_N Z,\quad
 X_N^*=(1+\delta_N)v_K\overline L_K/\delta_N,\quad
 E_N=\sqrt N(X_N^*-Z).
$$
[`shrinking_remainder_all`](../../ParticleLateStopRemainder.lean) gives $E_N\Rightarrow G\sim\mathcal N(0,V_\infty)$. [`shrinking_time_endpoint_weighted`](../../ParticleModerateEndpoint.lean) gives tightness. Neither specifies the joint law of $E_N$ and the live ranks.

**Limit in distribution**
$$
 N^p(t_N-K/N)\ \Rightarrow\
 c_M\left(A_{p,u}-\frac{u^p}{1+p}\right)
       +1_{\{p=1/2\}}\frac{G}{Z}.
$$
Here $A_{p,u}$ has law [`meshRankLaw`](../../ParticleMeshRankLaw.lean). It is independent of $G$. For a live rank moment of any fixed order $\alpha>0$, the joint limit with the corrected evidence is $(A_{\alpha,u},G)$ with independent coordinates. The dimension restriction enters the physical time expansion. [The rank law has unbounded upper support](../../ParticleTimeMomentSupport.lean). The [actual stopping-time moments](time-moments.md) through order two converge under `Model` alone. [The Lean proof](../../ParticleTimeModel.lean) uses a [travel estimate](time-travel.md) linear in one plus the largest initial radius. At $d=4b$ the [fitted corrected pivot](../../ParticleTimePilotPivot.lean) is asymptotically standard normal. For $d\ge4b$ the [uncorrected time fit](time-fit.md) gives a uniform upper-tail pivot even when the ratios oscillate in a compact positive interval.

## Three compiled branches

| Branch | Compiled result | Use |
|---|---|---|
| Ranks | [Integrated birth error](../../ParticleMeshBirthCell.lean) for each half-open cell and [all-index tail](../../ParticleMeshTail.lean) | Pass from any fixed prefix to the late totals |
| Joint law | [`mesh_disjoint_joint`](../../ParticleMeshDisjoint.lean) for any finite family and [`mesh_fractions_joint`](../../ParticleMeshFractionLaw.lean) for the actual live fractions | Keep the evidence Fourier factor on the same row |
| Strict hit | [`mesh_time_expansion`](../../ParticleMeshHitResult.lean) and [`mesh_moment_hit_joint`](../../ParticleMeshMomentHit.lean) using [`meshMoment_hit`](../../ParticleMeshHitLaw.lean) | Transfer the law at the deterministic index to the first strict hit |

### Deterministic description of the rank law

[`meshRankLaw_iff`](../../ParticleMeshLaw.lean) characterizes a probability law on the real line using only finite integrals. At step $j$ put $h_j=1/(j+1)$, $m_j=(j+1)^2$, and $a_i=(i h_j)^{1/p}$ for $0\le i\le m_j$. Choose a probability $\nu_j$ on $[0,1]^{m_j}$ with the moments
$$
 \int \prod_{i=1}^{m_j} y_i^{k_i}\,d\nu_j(y)
 =\prod_{i=1}^{m_j}\exp\left[-(a_i-a_{i-1})\psi\left(\sum_{\ell=i}^{m_j} k_\ell\right)\right],
 \qquad k_i\in\mathbb N.
$$
[Existence and the integral limit](../../ParticleMeshIdentification.lean) hold for every such choice. The characteristic function of $A_{p,u}$ at $r$ is
$$
 \lim_{j\to\infty}\int\exp\left(ir h_j\sum_{i=1}^{m_j}
 \left[1+\frac{\log\max(e^{-u},y_i)}{u}\right]\right)\,d\nu_j(y).
$$
Here $y_i$ represents the exponential of the **negative cumulative total** at $a_i$. Each increment enters every subsequent coordinate. [Summing the powers](../../ParticleMeshTelescope.lean) gives the argument of $\psi$ above. The logarithm is [clipped before evaluation](../../ParticleMeshCubeGrid.lean), making the test continuous even at $y_i=0$. [Stone–Weierstrass](../../ParticleMeshCompact.lean) extends the monomial comparison to this test. [The grid error](../../ParticleMeshMomentGrid.lean) vanishes as $j\to\infty$ after the population limit. [Tightness](../../ParticleMeshMomentTight.lean) and [Lévy's theorem](../../ParticleMeshWeak.lean) identify the probability measure. This construction needs no sample-path version of the increment process.

## Exact bridge between ranks and totals

Let $T_k(f)$ be [`gridTotal`](../../ParticleTotalStep.lean) on `.gaussian M`. For $a>0$ put
$$
 Y_k(a)=N T_k(1_{\{z<a/N\}}),\qquad
 F_k(a)=N^{-1}\#\{i:Nz(X_i(k))<a\}.
$$
[`meshTotal_bridge`](../../ParticleMeshRank.lean) gives on every stream
$$
 F_k(a)=\min\left(1,\frac{Y_k(a)}{Nv_k}\right),\qquad
 q_k<a/N\ \Longleftrightarrow\ Y_k(a)\ge Nv_k .
$$
If $q_k\ge a/N$, every earlier victim was outside the strict cut, so $Y_k=Nv_kF_k$ and at least one label is outside. Otherwise all live labels are inside and the dead contribution is nonnegative. The proof combines [`Small.before_cut`](../../ParticleLateCriticalRegion.lean) and [`rankMark_after`](../../ParticleLateRank.lean). Boundary ties are included in the first case. This identity avoids continuity assumptions about inverse quantiles or the size of the largest clone.

## Strict-hit expansion

Set $j_N=\lfloor N\log(N/u)\rfloor$ for large $N$ and $A_N(k)=N^{-1}\sum_i(Nz(X_i(k)))^p$. [`mesh_time_expansion`](../../ParticleMeshHitResult.lean) gives
$$
 N^p(t_N-K/N)
 =N^{p-1/2}E_N/Z+c_M\left(A_N(j_N)-u^p/(1+p)\right)+o_{\Pr}(1).
 \tag{1}
$$

1. **Peak coefficient.** At the unique minimizer $x_*$ put
   $$
   B_M=p_{\rm prior}(x_*)\,\mathrm{vol}\{w:D^2V(x_*)[w,w]\le4\},\qquad c_M=B_M^{-p}.
   $$
   [Rescaling the density](../../ParticleMeshHitEllipsoid.lean) gives $\pi(V\le2r^2)/r^d\to B_M$ as $r\downarrow0$. The global Hessian bound confines the rescaled set to a fixed ball. The quadratic limit holds off the [null ellipsoid boundary](../../ParticleMeshHitHessian.lean). Dominated convergence gives the mass. The independent [polar calculation](../../ParticleMeshPolar.lean) yields [the same constant](../../ParticleMeshTime.lean). The factor four comes from $V(x_*+rw)\sim r^2D^2V(x_*)[w,w]/2$ and the sublevel condition $V\le2r^2$. On this energy scale [the exact likelihood](../../ParticleMeshDeficit.lean) is $\exp(-(r^2)^b)$ at the boundary.
2. **Fluid centre.** Use [`likelihoodMass_mass` and `remainderCentre_eq_integral_mass`](../../StoppingCrossing.lean). The expansion $1-L=c_M z^p+o(z^p)$ gives $1-m(t)\sim c_M e^{-pt}/(1+p)$ by integration. [`centre_ratio`](../../ParticleShrinkingCentre.lean) yields $Ne^{-t_N}\to u$. Retain $t_N$ in (1). Even for exact $\rho/N$, replacing it by $\log(N/u)$ removes a nonvanishing centring term.
3. **Random index.** [`gaussian_stopping`](../../ParticleShrinkingGaussian.lean) gives $Nv_K\to u$ and $|K-j_N|/N\to0$ in probability. By [`gaussian_stop_cutoff_population`](../../ParticleLateStopEndpoint.lean) and [`gaussian_cutoff_upper`](../../ParticleLateCutoffUpper.lean), $Nq_K$ and $Nq_{j_N}$ are tight. Clip the summands at $R^p$. One replacement changes this average by at most $R^p/N$ by [population balance](../../PopulationBalance.lean). Send $N$ to infinity, then $R$ to infinity. Thus $N^p(1-\overline L_K)=c_M A_N(j_N)+o_{\Pr}(1)$. The [stopped version](../../ParticleMeshMomentHit.lean) keeps the Gaussian coordinate unchanged.
4. **Sign.** [`log_weight_time`](../../ParticleLateStopClock.lean) gives $t_N-K/N=\log(X_N^*/Z)-\log\overline L_K+\log m(t_N)$. Linearize the logs at $Z,1,1$. The observed deficit has the **positive** sign. The [one-event bracket](../../ParticleLateStopBracket.lean) costs $O(N^{p-1})$ if completed evidence is used in place of $X_N^*$.

## Rare births on a fixed prefix

Fix an integer $J>0$ and finitely many disjoint half-open intervals $I_i=[a_{i-1},a_i)$ of rescaled rank, starting at zero, with lengths $w_i$ and final endpoint $A$. Let $C_i(k)$ count live labels in cell $i$, and $P_{i,k}$ be the probability of a birth there conditional on the history **including the new deletion order**. Write $s=k/N$ and $h(s)=$ [`rareHolding M s`](../../ParticleE2Base.lean) evaluated at $x_*$. This is the probability of rejecting all $T$ attempts from the peak.

**[`mesh_cell_birth_error`](../../ParticleMeshBirthCell.lean).** For each cell the proof gives
$$
 \sum_{k<NJ}\mathbb E\left|
 P_{i,k}-\frac{h(s)C_i(k)+w_i e^s(1-h(s))}{N}
 \right|\longrightarrow0 .
 \tag{2}
$$
The two terms count exact copies and paths with at least one acceptance. Their sum gives the correct mean growth $w_i e^s$ if the expected count is $w_i e^s$.

* [`mesh_early_bound`](../../ParticleMeshBirthPrefix.lean) makes early clearance negligible even after multiplication by $N$. [`meshTotal_majorant`](../../ParticleMeshBirthCount.lean) supplies a common square-integrable majorant across indices. [`meshHistory_majorant`](../../ParticleMeshBirthHistory.lean) bounds the historical counts on the fixed prefix. Before clearance they equal the live counts. The [historical version of (2)](../../ParticleMeshBirthHistory.lean) lets the transform use increasing counts on every stream.
* Freeze the product kernel at $v_k$ using [`Peak.cutoff_cost_bound`](../../ParticleModeratePeakMismatch.lean) with $\eta=(A+C(NJ))/N$. For the sum of **unweighted** errors, $N\,\mathrm{eventWeight}_{k+1}$ is bounded below on $[0,J]$. The estimate costs $O_J(N^{-1/2})$ in mean by Cauchy–Schwarz. To pass from live to survivor averages of the difference, the victim is outside every cell and each kernel sends it inside with probability $O(A/N)$. Removing it therefore contributes $O_J(1/N)$ after summation. This uses the existing estimate all the way to time zero.
* For $g=1_{\{Nz\in I_i\}}$ split $P_{v_k}g(x)=h_s(x)g(x)+D_{s,N}(x)$ where $h_s(x)$ is the holding probability at $x$. In the first term **keep $N-1$** until the victim is known to be outside. [Joint continuity](../../ParticleE2Peak.lean) gives $h_s(x)=h(s)+o(1)$ uniformly on these shrinking cells and $[0,J]$. A generic $2/N$ error per event would survive the sum in (2).
* [`rareRemainder_iterate`](../../ParticleE2Acceptance.lean) gives $0\le N D_{s,N}\le C_M A$. Apply [`gaussian_total_control`](../../ParticleLateUniform.lean) and [`TotalControl.live`](../../ParticleLateLive.lean) to this bounded deterministic test separately at each event. The constant is uniform in the test and $v_k\ge e^{-J}$. Replacing the survivor average by the live average now costs $O_A(N^{-2})$ per event for $D_{s,N}$. Under the fluid live law, [strict-cut invariance](../../KernelInvariance.lean) gives exactly $e^s\int g(1-h_s)\,d\pi$. Uniform ranks give the second term in (2).

## A bounded transform and the joint Gaussian coordinate

For the [Laplace exponent](../../ParticleMeshExponent.lean) define
$$
 c(s)=\exp\left[-s-\int_s^\infty(1-h(v))\,dv\right],\quad
 z_\lambda(s)=\frac{1}{1+\lambda c(s)},\quad
 D_\lambda(s)=1-z_\lambda(s).
$$
[`rareHolding_tail`](../../ParticleE2Acceptance.lean) gives $1-h(s)\le C e^{-s}$. Thus $c'=-hc$, $z_\lambda'=h z_\lambda(1-z_\lambda)$ and $c(s)=e^{-s}+O(e^{-2s})$. The Laplace exponent per unit of rescaled rank is
$$
 \psi(\lambda)=D_\lambda(0)+
 \int_0^\infty e^s(1-h(s))D_\lambda(s)\,ds .
$$

For the actual [finite-prefix test](../../ParticleMeshFlow.lean), put
$$
 z_{\lambda,J}(s)^{-1}=1+(e^{\lambda e^{-J}}-1)
    \exp\left(\int_s^J h(v)\,dv\right).
$$
With $D_{\lambda,J}=1-z_{\lambda,J}$, a single interval of width $w$ and historical count $C$ contributes
$$
 z_{\lambda,J}(s)^C \exp\left(-w\int_s^J e^v(1-h(v))D_{\lambda,J}(v)\,dv\right).
$$
This gives the [exact terminal value](../../ParticleMeshFlowEnds.lean) $e^{-\lambda e^{-J}C}$, including $\lambda=0$. The [time derivative](../../ParticleMeshFlowAnalysisDeriv.lean) cancels the first-order contribution from (2). A [uniform step estimate](../../ParticleMeshFlowAnalysis.lean) and the count majorant control the [summed conditional error](../../ParticleMeshFlowDrift.lean). The [initial product](../../ParticleMeshFlowCentre.lean) supplies the contribution at zero. [Sending $J$ to infinity](../../ParticleMeshFlowLimit.lean) gives $e^{-w\psi(\lambda)}$. A single birth can enter only one cell, so [summed cross variation](../../ParticleMeshCross.lean) for disjoint cells is $O_J(1/N)$. The [product argument](../../ParticleMeshProductTest.lean) works for arbitrary fixed finite families, including touching intervals.

**At $d=4b$ use the same noise.** By [`normalizedRemainder_approx`](../../ParticleLateStopRemainder.lean), replace $E_N$ by $\sqrt N(T_{NJ}(L)-Z)$ with vanishing error as $N\to\infty$ then $J\to\infty$. [`totalComparison`](../../ParticleTotal.lean) reduces this to the original bounded initial test and completed birth innovations with tests at $(k+1)/N$.

Multiply the count test by the characteristic factor of the Gaussian approximation **through the current event**. Extend the [one-step comparison](../../BirthCharacteristic.lean), conditioning first at deletion and then on the completed past. The product of the two random increments has conditional absolute expectation at most $C_{J,t}\sum_iP_{i,k}/\sqrt N$ for fixed Fourier parameter $t$. Its sum is $O_J(N^{-1/2})$. For the Gaussian quadratic term use [`completed_event_covariance_L1`](../../RefreshDrivingCLT.lean) after returning to the completed filtration. The initial iid product has the analogous mixed error $O(N^{-3/2})$ per label. [The completed-event comparison](../../ParticleMeshJointTest.lean) and [the remainder transfer](../../ParticleMeshJointRemainder.lean) prove factorization. A marginal CLT with a multiplier measurable at initialization cannot by itself accommodate a terminal count.

## Discounted tail and assembly

For each fixed $a>0$ the required comparison is
$$
 \lim_{J\to\infty}\limsup_{N\to\infty}
 \Pr\left(\sup_{k\ge NJ}|Y_k(a)-Y_{NJ}(a)|>\varepsilon\right)=0 .
 \tag{3}
$$

1. [`gaussian_small_noise_discounted`](../../ParticleLateSmallNoise.lean) retains the starting weight $v_{NJ}$. The squared maximal noise cost is $O((a+1)e^{-J})$ on the $Y$ scale.
2. [The lower drift](../../ParticleMeshDrift.lean) involves the product of the total majorant and $\sum q_i/N$. [`meshCutoff_tail`](../../ParticleMeshCutoff.lean) controls this sum on one high-probability event through the first index past $2N\log N$. It compares at a small fixed fraction of the elapsed time using the logarithmic-horizon estimate and monotonicity.
3. The remaining pathwise tail costs at most $2/N$. [`meshTotal_tail`](../../ParticleMeshTail.lean) proves (3) over **all** later indices.

Let $W(0)=0$. In increment notation, [the joint transform limit](../../ParticleMeshDisjoint.lean) is
$$
 \mathbb E\exp\left(-\sum_i\lambda_i[W(a_i)-W(a_{i-1})]+itG\right)
 =\exp\left(-\sum_i w_i\psi(\lambda_i)-t^2 V_\infty/2\right).
$$
[`meshCells_law`](../../ParticleMeshCells.lean) uses cube coordinates $\exp(-[W(a_i)-W(a_{i-1})])$. Their prefix products are the cumulative coordinates $y_i$ in the [moment formula](#deterministic-description-of-the-rank-law). For the live fractions, [`mesh_fractions_joint`](../../ParticleMeshFractionLaw.lean) uses prefix products of these increments and the strict identity at $K$. In increment notation the fractions are $\min(1,W(a)/u)$. The [finite integrals above](#deterministic-description-of-the-rank-law) give the scalar law suggested by
$$
 \int_0^\infty (1-W(a)/u)_+\,p\,a^{p-1}\,da .
$$
The proof works entirely with finite-dimensional transforms and the actual row.

**Coefficient check.** [`meshExponent_expansion`](../../ParticleMeshTransform.lean) bounds the absolute quadratic expansion error by $\lambda^3$ for all $\lambda\ge0$. The [two scale identities](../../ParticleMeshCumulants.lean) follow by differentiating $e^s c(s)$ and $e^s c(s)^2$. The linear and quadratic terms agree with $\psi'(0)=1$ and
$$
 -\psi''(0)=c(0)^2+\int_0^\infty e^s c(s)^2\,ds
 =\mathrm{rareCoefficient}(M,x_*).
$$
This checks the contribution from initialization against [E2](../../ParticleE2.lean), which takes the population limit before the rare-level limit. For $h\equiv1$ the exponent reduces to $\lambda/(1+\lambda)$, giving variance two per unit width as in [the copy benchmark](../../ParticleE2Benchmarks.lean). These checks cannot establish (2), (3) or independence.

## Numerical check

[`endpoint_pilot.py`](endpoint_pilot.py) calls the existing [`simulate`](../../numerical/evidence.py) with $d=4$, $b=1$, standard Gaussian prior, $V(x)=\|x\|^2$, $S=I$, $T=1$, $\delta_N=4/N$. Here $Z=1/4$, $u=1$, $p=1/2$ and $c_M=\sqrt2$. If $P$ is the gamma CDF of shape two and rate one, then $z=P(V/2)$ and $e^{-t_N}=P(P^{-1}(\delta_N/(1+\delta_N))/2)$. The script checks the exact fraction identity at both ranks on every run, and checks the predicted first and second cumulants by quadrature.

The first statistic is $e^{-Y_K(1)}$. The joint statistic is $e^{-Y_K(1)-2(Y_K(2)-Y_K(1))}$. The error is the left side of (1) minus its two explicit terms. The transform predictions are $0.50412823$ and $0.17325150$, with E2 coefficient $0.98820060$. Each initial run uses 1,024 trajectories. The replication uses 2,048 fresh trajectories. Parentheses give Monte Carlo standard errors.

| $N$ | First mean | Joint mean | Median absolute error | Correlation of first statistic with $E_N$ |
|---:|---:|---:|---:|---:|
| 32 | 0.49032 (0.00980) | 0.16866 (0.00711) | 0.08924 | −0.455 |
| 128 | 0.48596 (0.00968) | 0.17391 (0.00685) | 0.05175 | −0.263 |
| 512 | 0.48557 (0.00949) | 0.17270 (0.00668) | 0.02674 | −0.107 |
| 512, replication | 0.50977 (0.00667) | 0.17809 (0.00476) | 0.02632 | −0.132 |
| Proposed limit | 0.50413 | 0.17325 | 0 | 0 |

The first mean was below the prediction at all three populations, about two standard errors below at 512. The replication did not reproduce that shortfall. Both samples at 512 still show dependence on evidence. The theorem asserts independence in the limit and gives no rate for this finite-population discrepancy. All 10,240 checks of the strict fraction identity passed within $10^{-11}$. The observed residual is consistent with (1). A few moments of a single symmetric fixture cannot establish the limiting law or independence.

~~~sh
PYTHONPATH=. python3 -B research/particle-landscape/endpoint_pilot.py
~~~
