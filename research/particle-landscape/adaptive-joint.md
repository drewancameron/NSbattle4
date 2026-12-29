# The adaptive joint CLT

**Proved in Lean · 28 December 2026.** [`ParticleReview.adaptiveGeneralJointCLT`](../../ParticleAdaptiveJoint.lean#L68) gives the survivor-tuned sampler and its deterministic oracle the same joint Gaussian limit on every fixed horizon. Learning the proposal covariance preserves the oracle's first-order law for the live cloud, both masses and clocks and the evidence process. For each fixed $\delta>0$ and $H>t_\delta$ the comparison includes the evidence reported at the first strict stop.

[Full Lean target](AdaptiveJointTargets.lean#L231) · [Proof of the target](AdaptiveJointTargets.lean#L257) · [Public examples](CheckExtensions.lean#L3624) · [Original theorem](../../Solution.lean#L17) · [Original statement](../../model/Challenge.lean#L837) · [Completion checks](#completion-checks)

## Using the theorem

Import `ParticleExtensions` and open `NestedSampling ParticleReview`. For `M : Model d`, `F : Tests M m l`, `hκ : 0 < κ` and `hH : 0 ≤ H`, use the following lines inside a proof.

```lean
obtain ⟨hm,hb,hc,ν,hg,both⟩ := adaptiveGeneralJointCLT M κ F H hκ hH
have fitted := both (rawRule M κ) (.inl rfl)
have oracle := both (rawOracleRule M κ) (.inr rfl)
```

The first three witnesses give mass, backward and covariance regularity. `hg` describes the centred Gaussian law `ν` on continuous vector paths. It is chosen before either algorithm. Both `fitted` and `oracle` satisfy all nine [conclusions](AdaptiveJointTargets.lean#L216) with that law. The comparison is distributional. Each algorithm runs on its own physical row.

| Fields of `RawConclusions` | Result |
|---|---|
| `positive` | [Both physical cutoffs are positive almost surely](../../ParticleAdaptiveRawCutoffs.lean) on each row. |
| `raw`, `polygonal` | [Vector $J_1$ and uniform polygon convergence](../../ParticleRawJointPaths.lean) to the same continuous law, including $H=0$. |
| `rawMoments`, `polygonMoments` | [All seven moment fields](../../ParticleRawJointDefs.lean#L80) for each path, including mixed products with repetitions and uniform two-time covariances. |
| `evidence` | [Joint $J_1$ convergence](../../ParticleRawExtended.lean) after adjoining dead sum, remainder and total. |
| `observation` | [Uniform scaled bias and actual covariance](../../ParticleRawObservationScale.lean) on the original data scale. |
| `companions` | [Uniform row $L^2$ comparisons](../../ParticleRawCompanions.lean) for every live mean, both masses and both clocks, and the log Taylor rate. |
| `stopped` | [A measurable, uncapped first strict hit](../../ParticleRawStop.lean) on every stream for every fixed $\delta>0$. If $t_\delta<H$, the index is consistent and the reported evidence satisfies the CLT. |

## Scope of the sampler

At event $k+1$ the fresh order picks one worst label among $N=n+2$. The [fitted rule](../../ParticleAdaptiveRawRule.lean) uses $\kappa$ times the covariance of **all** $N-1$ survivors, with divisor $N-1$, including any tied copies and the future seed. A singular fit gives the identity. The chosen matrix stays fixed for all $T$ attempts, including rejections. The [oracle](../../ParticleAdaptiveRawRows.lean) uses $\kappa\operatorname{Cov}_{\mu_{k/N}}X$. The proofs use the original product noise and the existing prior second moment. The temporary spectral bounds depend on the horizon. Neither algorithm takes those bounds as inputs.

For $t\in[0,H]$ put $k=\lfloor Nt\rfloor$, $u=k/N$, $a=r_t=e^{-t}$ and $q=q_k$, the current maximum mass. The record $\Lambda_k$ gives weight $1/N$ to the initial labels and each completed birth. The interpolated record $\bar\Lambda_t$ adds the fraction $Nt-k$ of birth $k+1$. [Live means, cutoffs, evidence and stopping](../../ParticleAdaptiveObservations.lean) use completed events. The polygon includes the actual value at $H$ even in a partial last cell.

## Phase 1. Live likelihood and completed evidence

### A common finite-row bound

Write $C_a=1_{\{z<a\}}$, $\mu_k^N$ for the empirical live law, $\Xi_N$ for the centred root-$N$ interpolated record and $U_N(t)=\Xi_N(t,C_a)$. The [nesting bound](../../ParticleRawLiveBound.lean) holds on every stream for $|f|\le B$,
$$
|\mu_k^N f-\Lambda_k(C_af)|\le B\,|1-\Lambda_k C_a|.
$$
Every deletion has rank at least $q$. If $q\ge a$, all historical labels passing the cut remain live. If $q<a$, all live labels pass and the surplus consists of deletions. Equality belongs to the first case. The same bound holds with $B$ taken only over ranks between $q$ and $a$, counting every copy.

With $V_N^f(t)=\sqrt N(\mu_k^N f-\mu_t f)$, the fractional birth gives
$$
|V_N^f(t)-\Xi_N(t,C_af)|\le B|U_N(t)|+2B/\sqrt N .
$$
[Supremum moments of all positive integer orders](../../ParticleRawLiveMoments.lean) follow from the two moving cuts at deterministic mass $r_t$. This bound needs only bounded Borel marks. The uniform trace comparison in phase 2 uses continuity.

### The likelihood comparison

For $L(x)=G(z(x))$, [`likelihoodMass`](../../StoppingCrossing.lean#L17) is continuous on $[0,1]$. Applying the strip bound to $L-G(a)$ bounds the discrepancy by $\omega_G(|q-a|)\,|1-\Lambda_k C_a|$. The [direct proof](../../ParticleRawLikelihood.lean) uses $\omega_G(x)\le\varepsilon+2\|G\|_\infty x/\eta$ for a suitable $\eta>0$. Fourth moments of the scaled cutoff and count absorb the second term. Sending $\varepsilon$ to zero gives the [likelihood companion](AdaptiveJointTargets.lean#L68) in row $L^2$ of the time supremum. For $t>0$, [the shell trace](../../ParticleRawGaussianRegularity.lean#L28) is $G(r_t)$. At zero the unit cut has zero fluctuation.

### Exact quadrature

With $v_j=e^{-j/N}$ and deleted point $D_j$ the estimator is
$$
S_k=\sum_{j=1}^k(v_{j-1}-v_j)L(D_j),\qquad
R_k=v_k\mu_k^N L,\qquad \widehat Z_k=S_k+R_k .
$$
[G5.10](../../model/Challenge.lean#L319) uses auxiliary dead weights $v_j/N$. [G5.53](../../CompletedEvidenceComparison.lean) uses the exact differences on the cumulative record minus live mean. [Summation by parts](../../ParticleRawEvidenceWidths.lean) recovers the [exact estimator](../../ParticleAdaptiveObservations.lean#L19) by multiplying only the auxiliary dead sum by $N(e^{1/N}-1)$. The remainder keeps its weight $v_k$.

The width correction and the difference $v_k-r_t$ times the live mean together lie in $[0,1/N]$. The fractional record terms enter with the opposite sign and their combined magnitude is also at most $1/N$. Thus [`evidence_projection_bound`](../../ParticleRawEvidenceProjection.lean) gives the stronger constant **one** on every stream, uniformly for all $t\ge0$,
$$
\left|\sqrt N(\widehat Z_k-Z)-r_t\Xi_N(t,L)
-\int_0^t r_s\big(\Xi_N(s,L)-V_N^L(s)\big)\,ds\right|\le 1/\sqrt N .
$$
For the limiting record field $\Xi$, put $U_t=\Xi_t(C_{r_t})$. Then
$$
V_t^L=\Xi_t(C_{r_t}L)-G(r_t)U_t,\qquad
\mathcal E_t=r_t\Xi_t(L)+\int_0^t r_s\big(\Xi_s(L)-V_s^L\big)\,ds.
$$
The three additional coordinates are $(\mathcal E_t-r_tV_t^L,\ r_tV_t^L,\ \mathcal E_t)$. At zero they give zero and two copies of the initial likelihood fluctuation.

## Phase 2. All original live tests

For every original base mark $f$ the [raw live comparison](../../ParticleRawLiveTransfer.lean) gives
$$
\left\|\sup_{0\le t\le H}|V_N^f(t)-\Xi_N(t,C_{r_t}f)+c_tU_N(t)|\right\|_2\to0,\qquad
c_0=0,\quad c_t=\tau_{r_t}(f)\quad(t>0).
$$
A general mark can vary along a likelihood surface. The [bounded-reference proof](../../ParticleAdaptiveLiveComparison.lean) uses the following steps to keep the supremum inside the norm.

1. **The tied shell.** The [grid expansion](../../ParticleAdaptiveLiveGridExpansion.lean) applies the shifted trim at $u=k/N$ with the trace at $t$. It accounts for all boundary labels. Separate comparisons for $f$ and $1$ keep the varying coefficient outside the empirical process. The remaining oriented integral is
   $$
   \frac{\sqrt N}{r_u}\int_{r_u}^{q}\big(\tau_b(f)-\tau_{r_t}(f)\big)\,db .
   $$
2. **Near zero.** The residual vanishes at zero. For $0<t\le\eta$, the integral is bounded by $2Be^H Q_N(\eta)$ where $Q_N(h)=\sqrt N\max_{k\le\lfloor Nh\rfloor}|q_k-r_{k/N}|$. The [initial cutoff estimate](../../ParticleAdaptiveLiveStrip.lean) uses the mass comparison and the time modulus of the unit cut, which starts at zero. Taking the row limit before shrinking $\eta$ avoids a trace assumption at mass one. The proof treats $H=0$ directly.
3. **Away from zero.** On $Q_N(H)\le R$, all integration points lie within $R/\sqrt N+1/N$ of $r_t$. [Continuity of the trace](../../WordShellContinuity.lean#L208) gives uniform control around $[r_H,r_\eta]\subset(0,1)$. On the complement, the [interior estimate](../../ParticleAdaptiveLiveInterior.lean) uses $2Be^H Q_N(H)^2/R$ and a fourth moment. This includes $t=H$.
4. **Return to the raw rows.** Each rule agrees with its [own bounded reference](../../ParticleAdaptiveRawRows.lean#L39) through the fractional birth off an event $B_N$ of vanishing probability. For raw residual supremum $D_N$, the exceptional part costs at most $\|D_N\|_4\Pr(B_N)^{1/4}$ in $L^2$. The [transfer](../../ParticleRawComparison.lean) needs no activation rate.

The [mass and clock comparisons](../../ParticleRawPhysicalComparison.lean) give $-r_tU_t$ for both mass limits and $+U_t$ for both clocks. The [Taylor estimate](../../ParticleRawTaylor.lean) separately controls the log remainder on positive cutoffs at rate $O(N^{-1/2})$ in each requested even norm.

## Phase 3. One law for the complete vector

[`exists_rawSource_law`](../../ParticleRawSourceLaw.lean) invokes the [physical path theorem](../../ParticleRawVariance.lean#L36) once. The [source list](../../ParticleRawSource.lean) has $m+1+l$ slots. It prepends the likelihood to the fixed records and keeps every moving base cut, including the unit and likelihood marks and all repetitions. The unit cut determines the two mass and two clock limits, so these need no separate source slots.

The [backward series](../../ParticleRawBackward.lean) uses the true oracle at each integration time. On a fixed horizon the deterministic oracle agrees with an inactive spectral band on every ordered simplex. The [kernel](../../ParticleAdaptiveRawCovariance.lean) retains the initial cloud and innovations through the earlier time. [Positive semidefiniteness](../../ParticleRawBackwardPositive.lean) holds for bounded Borel tests. [`rawJointCov`](../../ParticleRawJointDefs.lean#L22) applies `projectField` in both slots of `rawXiCov`. The [regularity proof](../../ParticleRawGaussianRegularity.lean) establishes the inner and outer evidence integrals and nonnegative variances.

The [live map](../../ParticleRawLiveGaussian.lean) anchors the unit cut at zero. Its [input law](../../ParticleRawSourceInput.lean) already has that anchor almost surely. The [full projection](../../ParticleRawGaussianProjection.lean) gives all Gaussian contrasts, including singular ones. The [source polygon distance](../../ParticleRawSourceApproxSup.lean) and [full error bound](../../ParticleRawFullError.lean) give a continuous approximation on each original row with vanishing uniform $L^2$ error. [One assembly](../../ParticleRawJointPaths.lean) yields vector $J_1$, uniform polygon convergence and the extended evidence law. [Moment transfer](../../ParticleRawJointMoments.lean) gives both moment packages. [Rescaling](../../ParticleRawObservationScale.lean) gives uniform $\sqrt N$ bias and $N$ times actual covariance.

## Phase 4. The reported estimator and the public theorem

For fixed $\delta>0$, $K$ is the first $k\ge1$ with $R_k<\delta S_k$. Equality continues the run. The first dead increment is positive, the sum increases and $R_k\le v_k\to0$. Hence [a hit exists on every stream](../../ParticleRawStop.lean), even for singular fits. The index and stopped total are measurable. The [unique positive fluid crossing](../../EvidenceCentre.lean#L108) $t_\delta$ is independent of $H$.

For $t_\delta<H$, the [gap estimate](../../ParticleRawGapLLN.lean) controls $R-\delta S$ in supremum $L^2$ through $H$. The fluid gap is strictly decreasing. Its positive lower bound before $t_\delta-\varepsilon$ excludes early hits and one negative grid value after the crossing forces a hit. Thus $K/N\to t_\delta$ in probability. [Random-time evaluation](../../ParticleRawRandomTime.lean) projects $K/N$ into $[0,H]$ only to evaluate the continuous approximation. On the event $K/N\le H$ the grid observation uses exactly event $K$. The probability of the remaining event vanishes. The evidence centre is constant, so the [public theorem](../../ParticleAdaptiveJoint.lean#L68) gives
$$
\sqrt N(\widehat Z_K-Z)\Rightarrow
\mathcal N\big(0,\operatorname{Cov}(\mathcal E_{t_\delta},\mathcal E_{t_\delta})\big).
$$

## Completion checks

- `lake env lean research/particle-landscape/AdaptiveJointTargets.lean` checks the three initial claims and [`AdaptiveTarget.verified`](AdaptiveJointTargets.lean#L257) against the original `Goal` using only `ParticleExtensions`. It also compares the Taylor error with the two observation slots. Both printed axiom lists contain only `propext`, `Classical.choice` and `Quot.sound`.
- [Ten public examples](CheckExtensions.lean#L3624) cover both rules, $H=0$, the interior and endpoint of a partial final cell, every fit at $N=2$, a singular first fit for arbitrary $N$, ties at the strict cut, duplicate and constant marks, degenerate Gaussians, both clock signs, live–evidence and two-time evidence covariance and the uncapped stop.
- The [verification record and commands](next-session.md#recheck-from-the-project-root) cover the public examples and both axiom audits. The [proof crosswalk](proof-review.md#use-the-original-non-adaptive-proof-as-the-benchmark) relates the equation numbers to the Lean files for the event law, the shifted trim and the evidence projection.

All clauses of `Goal` are closed. A fluctuation law for $\sqrt N(K/N-t_\delta)$, shrinking adaptive tolerances, growing horizons and adaptive posterior variance estimation are separate questions.
