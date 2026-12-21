# Review of the particle refreshment extensions

14 December 2026 · [Plan under review](KERNEL_EXTENSION_PLAN.md) · [Current theorem](Solution.lean#L17)

**Progress since the review.** Import [KernelExtension](KernelExtension.lean). G4.18 now holds under prior invariance. Reversible factors give the joint record and moving-cut path theorem with moments. A rank-preserving map with a measurable right inverse gives a record theorem on standard Borel targets, including a prior with infinite second moment. The full observation law for general schedules remains open. [Scheduled source bound](RefreshSourceBound.lean) · [Scheduled paths](RefreshRecordCutMoments.lean) · [Target paths](RankKernels.lean)

## Original review

**Move the historical concentration argument first.** It can remove two Gaussian dependencies at once. The first is the use of a bounded spatial density to prove diffuseness. The second is the need to identify every historical mass level with one physical site to estimate its multiplicity. I would test the second change together with a direct birth bracket estimate and a weaker trace argument on the existing Gaussian rows before generalising the sampler.

The box is a good first new random walk. A more ambitious theorem worth testing would cover **any fixed finite sequence of prior-reversible Borel Markov moves, each followed by rejection outside the strict cut**. This includes singular and discrete proposals, as well as nonreversible ordered products. The arguments below are a proposed proof route. The compiled theorem still covers Gaussian increments.

## 1. Two consequences of the same historical estimate

Use the existing smooth model, prior mass coordinate $z$, $N=n+2$, $J=\lceil NH\rceil$, and $K=\mathtt{historyConcentrationConstant}(M,H)$. The historical measure $\Lambda_k^N$ counts the $N$ initial positions and births 1 through $k$, with multiplicity, divided by $N$.

**Limit paths.** For $0\le f\le B$, take $B=1+\|f\|_\infty$ and $x=N\eta/(KB)$ in [G3.10](HistoricalConcentration.lean#L302). For $\eta>0$,

$$
\Pr\{\Lambda_H^{N,\mathrm{interp}}f>2K\pi f+\eta\}
\le \exp[-N\eta/(KB)].
$$

The last birth is fractionally weighted or absent, so the interpolant is bounded by the record at $J$. This proves the proposed implication to [RecordEndpointTail](RecordDiffuseness.lean#L21) with coefficients $(2K,0)$, including $H=0$. The [support argument](RecordDiffuseness.lean#L141) gives domination by $2K\pi$ simultaneously at all times, hence nullity at a random level too. In Lean, [recordAt_le_ceiling](RecordTightness.lean#L111) is private. Expose it or use time monotonicity and the ceiling grid identity. Convert the real probability bound to the measure-valued limit. The original time-specific spatial inequality can remain a separate Gaussian result.

**Finite rows.** Partition $[0,1)$ into $N$ half-open bins $I_i=[i/N,(i+1)/N)$. Every physical mass lies in this range. Each deterministic indicator $w_i=\mathbf 1_{\{z\in I_i\}}$ has prior mean $1/N$. Pathwise,

$$
A_N=\sup_{k\le J,\,a\in\mathbb R}\Lambda_k^N\{z=a\}
\le \max_{i<N}\Lambda_J^N w_i .
$$

Apply [recordMean_family_lpNorm_le](HistoricalHigherMoments.lean#L107) with $B=1$. For every integer $p\ge1$,

$$
\|\sqrt N A_N\|_p\le K(2+\log N+p)/\sqrt N\longrightarrow0.
$$

The maximum on the right is measurable. For $A_N$ itself use the finite maximum over the masses of the $N+J$ recorded labels at $J$. This yields the rate needed in [G4.19](HigherAtomMoments.lean#L19) and the [moving-cut jump bound](RecordCutJumpBound.lean#L174), with a larger horizon constant. It works even when two different sites lie on the same shell. Keep the exact Gaussian copy law as a separate result.

For a new kernel both arguments require a fresh proof of G3.10 on its actual rows. A common positive kernel $D$ with $P_af\le Df$ pointwise for $f\ge0$, $D1\le c$ and $\pi D\le c\pi$ gives the same exponential recursion with $c$ replacing $2^T$. The [expected record bound](RecordDomination.lean#L132) applied to $\{z=0\}$ also gives positive cutoffs at all finite indices by a countable intersection. This avoids relying on [fixed translations](FixedNoise.lean) for state-dependent moves.

## 2. A shorter route from the drift estimate to the birth bracket

Keep the actual fresh permutation, the uniform choice among all $N-1$ survivors, and the transition at a tied seed. Given the completed history through $k$ and the order of event $k+1$, let $q_k$ be the deleted mass, $\mu_k^-$ the survivor probability, and $\beta_k=\mu_k^-P_{q_k}$. Use the innovation $f(B_{k+1})-\beta_k f$. The variance includes the random seed choice.

The [pathwise trim](CutoffDynamics.lean#L98) retains the actual sum of the tied live labels. Dropping that term costs at most $\|f\|_\infty A_N$. [Removing one label](PhysicalCutoffDrift.lean#L201) costs at most $2\|f\|_\infty/N$ in the prediction. See the [boundary estimate](PhysicalCutoffDrift.lean#L96). No choice of a representative for the whole shell is needed.

Rebuild [G3.44](DriftCoordinateMoment.lean#L181) using the bin estimate. For $k<\lfloor NH\rfloor$ and **each deterministic** bounded Borel $f$,

$$
\|\beta_k f-\pi_{r_{k/N}}f\|_2\le C_H\|f\|_\infty/\sqrt N,\qquad r_s=e^{-s}.
$$

Here $\pi_a$ is the prior conditioned on $z<a$. The constant is uniform in $f$, so one may substitute a different deterministic test at each event. No supremum over the Borel unit ball occurs. Replacing $k/N$ by $(k+1)/N$ in the live centre costs at most $2\|f\|_\infty(1-e^{-1/N})$.

Apply this estimate to $f,g,fg$. For tests bounded by $B$, the deletion-history covariance differs in $L^1$ from the deterministic live covariance at $(k+1)/N$ by $O_H(B^2/\sqrt N)$. The completed-history bracket is the conditional expectation of this deletion-history covariance by [the tower identity](BirthBracket.lean#L85). Conditional expectation contracts $L^1$ and fixes the deterministic target. Thus the sum of the absolute errors divided by $N$ tends to zero in $L^1$, also bounding the error of every partial sum. The remaining deterministic Riemann sum uses the original time regularity of the backward tests.

This targets [completed_event_covariance_L1](BirthVarianceL1.lean#L99) and [completedBorelTimeBirthBracketLLN_right](BorelBirthBracket.lean#L448) together. It avoids the exact order-independence assertion in [CompletedBirthBracket](CompletedBirthBracket.lean#L76), which can fail for ties at distinct sites. It also bypasses weak path LLN identification for this part of the CLT. The endpoint-tail proof remains useful for a standalone LLN.

## 3. How far to generalise the move

**Low-risk version.** After §1, use a reflection-invariant increment probability $\nu$ such that $\nu\{e:z(x+e)=u\}=0$ for every $x,u$. This retains the current continuity and single-site proofs after restricting null-set arguments to shells. It covers all absolutely continuous symmetric increments, even with unbounded density. It also covers a random direction independent of the seed, with an atomless symmetric step conditional on each nonzero direction. Strong convexity gives at most two intersections with any potential level on that line. Coordinate moves follow immediately, including in displaced, correlated Gaussian models. Atomlessness of a general vector law alone does not imply this condition.

**Broader version to test.** Take fixed $\pi$-reversible Borel Markov kernels $R_1,\ldots,R_T$ with measurable draws from fresh noise. Define, at every seed including the boundary,

$$
K_{i,a}f(x)=f(x)+\int_{z(y)<a}(f(y)-f(x))R_i(x,dy),
\qquad P_a=K_{1,a}\cdots K_{T,a}.
$$

An unconstrained Hastings step for the prior can be $R_i$. For a state-dependent density $q(x,y)$ use the accepted density $\min\{q(x,y),p(y)q(y,x)/p(x)\}$ and put the remaining mass at $x$. This includes a fixed-step Langevin proposal with the full Hastings correction. A move rejected by either rule consumes its attempt. Censoring preserves detailed balance on the strict sublevel by restriction of the off-diagonal flux. Sequential application preserves $\pi_a$. The product can fail to be reversible. The following estimates are independent of spatial densities.

- $D=(I+R_1)\cdots(I+R_T)$ works with $c=2^T$. For $S=\{l\le z<u\}$ the one-attempt change is bounded by $2\|f\|_\infty R_i\mathbf1_S$. Its prior mean bound follows from $\pi R_i=\pi$.
- Telescoping gives a common envelope for $C_aP_a-C_vP_v$ on the unit ball, $a,v\in[l,u]$, with $C_a=\mathbf1_{\{z<a\}}$ acting by multiplication,

  $$
  e_{lu}=\mathbf1_S+2\sum_{i=1}^T (I+R_1)\cdots(I+R_{i-1})R_i\mathbf1_S .
  $$

  Its supremum is at most $2^{T+1}-1$ and its prior mean at most $(2^{T+1}-1)(u-l)$. These imply the required $L^2$ bound. This includes the endpoint cells. [Current envelope](WordCellEnvelope.lean#L43)
- For $a_j\to a$ with $a_j\le a$, $\mathbf1_{z(y)<a_j}\to\mathbf1_{z(y)<a}$ **even at equality**. Bounded convergence, first for one attempt and then through the composition, gives the passage for pointwise converging uniformly bounded tests at each fixed seed. This is the direction used for [rational words](WordApproximation.lean#L113). Two-sided continuity can fail for atomic proposals.

Fixed finite mixtures of these products, including independent bounded random attempt counts, inherit the estimates by averaging the envelopes. A move whose proposal itself changes with the cutoff, such as sampling on a constrained chord, needs a new cutoff estimate. Even independent constrained refresh has a separate issue. Its dominance by a single $D$ with $\pi D\le c\pi$ for all seeds and all $a>0$ would imply $\pi_a\le c\pi$ for all $a$, impossible as $a\downarrow0$.

Stationarity of the whole replacement supplies the fluid cancellation and contractions. The physical support rule, Borel and approximation properties, common domination and cutoff estimates still need justification. Use the same $P$ in the physical law, admissible record words, backward generator $C_{r_s}(P_{r_s}f-\tau_{r_s}f)$ for $s>0$, and both slots of the covariance. Keep the generator zero at time zero. [Current definitions](model/Challenge.lean#L397)

### The remaining trace question

For the broader version, replace continuity of the trace of each word in the integrated drift proof. For a fixed bounded Borel $f$ set $F(a)=\pi(C_af)$. Disintegration gives $F'(a)=\tau_a f$ almost everywhere on $(0,1)$, using mathlib's `IntervalIntegrable.ae_hasDerivAt_integral`. The inverse map $-\log$ is Lipschitz on $[e^{-H},1]$, so this holds at $r_s$ for almost every $s\in(0,H)$.

In [G4.48](LocalShellStripLimit.lean#L51) put $u=\lfloor Ns\rfloor/N$, $q=q_{\lfloor Ns\rfloor}$ and $c=\tau_{r_s}f$. The expression before the factor $\sqrt N/r_u$ is

$$
[F(q)-F(r_s)-c(q-r_s)]-[F(r_u)-F(r_s)-c(r_u-r_s)].
$$

On $Q_N=\max_{j\le\lfloor NH\rfloor}\sqrt N|q_j-r_{j/N}|\le R$ both arguments are within $R/\sqrt N+1/N$ of $r_s$. Differentiability makes the scaled difference tend uniformly to zero there for fixed $R,s,f$. On the complement the global bound $2e^H\|f\|_\infty Q_N$ and the fourth moment give an $L^2$ error of order $1/R$. Take $N\to\infty$ and then $R\to\infty$.

For [G4.60–63](IntegratedResidualLimit.lean#L90), fix each deterministic ordered tuple first and apply this argument to its bounded Borel response, then use the existing uniform domination at each depth. The exceptional time set may depend on that tuple. This would give the integrated conclusion only. Retain continuity for bounded continuous **base** observables in the uniform live projection via [the geometric trace lemma](WordShellContinuity.lean#L163). The two live uses of the general word lemma, in [LiveCompanionRegularity](LiveCompanionRegularity.lean#L31) and [LiveInteriorShell](LiveInteriorShell.lean#L111), take the empty word.

## 4. Live adaptation

The proposed cancellation is correct for a **single mixture of whole replacement laws** with the weight chosen after deletion and before choosing the parent. Drawing a new component independently at each attempt gives a different kernel. Conditioning on the sampled component when computing the bracket omits the between-component term in the exact conditional variance. The proposed moment bounds would make this term negligible in the limit.

The missing step is to obtain moment bounds on the adaptive rows themselves. For two fixed replacements use the three letters $C_a,C_aP_a^0,C_aP_a^1$ and the common majorant $D_0+D_1$. The predictive drift is a convex combination of the two component drifts on the same cloud. Bound it by their maximum in the [word recursion](WordOrbitDrift.lean#L99). The number of letter patterns at depth $k$ grows from $2^k$ to $3^k$, so its logarithm is still linear in depth. Prove the source, word and fourth moment estimates with these changes before using consistency of the weight.

A clean first case takes $\hat\lambda_k=G(\mu_k^-h)$, with $h$ bounded continuous and $G$ Lipschitz into $[0,1]$. At time $s$ in cell $k$ compare with $\lambda_s=G(\pi_{r_s}h)$. The **exact** change in root-scaled prediction at the same physical cutoff, relative to the mixture with weight $\lambda_s$, is

$$
(\hat\lambda_k-\lambda_s)\sqrt N\,\mu_k^-(P_{q_k}^1-P_{q_k}^0)f .
$$

The first factor should be $O_{L^4}(N^{-1/2})$ from the live bound and the one-label correction. The second is the difference of two root-scaled prediction errors about the **same** $\pi_{r_s}f$, hence $O_{L^4}(1)$ by the two component bounds. Hölder and integration give $O_{L^2}(H/\sqrt N)$ for the supremum of the accumulated change for a fixed bounded test. Equivalently, at the actual cut, stationarity permits subtracting $\pi_{q_k}$ from $\mu_k^-$ inside the second factor.

For the bracket, use the actual mixture prediction for $f,g,fg$ in §2. Each component has the same centre, so this estimate needs no rate for the mixture weight. The weight matters to the backward response. Test the deterministic time schedule first. A bounded $h$ only guarantees a Lipschitz bound for $a\mapsto\pi_a h$ away from zero. Working with the separate letters avoids requiring a global Lipschitz extension down to zero. Live covariance fitting needs additional control of the unbounded statistics and of the continuum of kernels.

## 5. Examples that distinguish the claims

| Example | What to check |
|---|---|
| Gaussian walk, then a uniform centred box | Recover the exact original row law, record words and covariance, then exercise the discontinuous increment density. Use displaced and noncommuting Gaussian prior and likelihood covariances as well as the centred case. |
| One prior draw per attempt, rejected outside the cut | At fixed $a>0$ the answer is $P_a=(1-a)^T I+[1-(1-a)^T]\Pi_a$ where $\Pi_a f=\pi_a f$. This gives a solvable check of survivor copies and clock covariance, including at a boundary seed. |
| Random-scan coordinate Metropolis | Tests singular conditional proposals under the shorter shell-avoidance argument. |
| Reflection $x\mapsto-x$ for a centred radial prior and potential | At a nonzero interior seed a single attempt moves to another site on exactly the same shell. At a tied seed it holds. This is a direct test of §§1–3 beyond the original single-site proof. |
| Two ordered conditional Gaussian redraws | Tests a genuinely nonreversible product with singular factors. |
| Two verified replacements with weight $\mu_k^-L$ | The likelihood is bounded by one. Check the backward law with deterministic weight $\pi_{r_s}L$ and the full mixture bracket. |

For the ordered redraws take a bivariate standard-marginal Gaussian prior with correlation $0<\rho<1$. Let $R_i$ redraw coordinate $i$ conditional on the other. At cut one, acting on $f(x)=\sin x_1$ with $v=1-\rho^2$,

$$
R_1R_2 f=e^{-v/2}\sin(\rho x_2),\qquad
R_2R_1 f=e^{-v(1+\rho^2)/2}\sin(\rho^2 x_1).
$$

These differ on a set of positive prior measure. Bounded convergence as $a\uparrow1$ preserves a positive restricted $L^1$ difference for cuts sufficiently close to one. Each censored factor is self-adjoint under $\pi_a$, so the reversed product is the adjoint. This verifies nonreversibility at interior cuts.

Keep the full acceptance checks in the [plan](KERNEL_EXTENSION_PLAN.md#acceptance-checks-and-later-results), including the strict stop when $t_\delta<H$. The recorded-only variance estimator requires a separate quadrature argument. The [clock identity](CLOCK_VARIANCE_EXCESS.md) for a stationary, nonreversible product would have the sum of the two orientations $\langle h^b,P h^c\rangle+\langle h^c,P h^b\rangle$ in the excess integrand. Stationarity gives no general sign.

### A separate clock result worth trying

For a symmetric increment walk with even $T=2m$, the strict excess argument can use rejection near the **terminal** boundary. For fixed $b>0$, take a nonzero support vector $e$ of the increment law and maximise $e\cdot x$ on the compact closure of $A_b=\{z<e^{-b}\}$, here indexed by time. At a maximiser $x_*$, $x_*+e$ lies strictly outside the closure. By continuity, for $s<b$ close to $b$, a neighbourhood of increments of probability $d>0$ is rejected throughout a neighbourhood of $x_*$. This neighbourhood intersects $A_s\setminus\overline{A_b}$ in positive live mass.

On that part of the collar the [positive response equation](CLOCK_VARIANCE_EXCESS.md#1-the-terminal-clock-response-has-zero-trace-at-the-moving-boundary) gives $w_s^b\le e^{b-s}-1$, and everywhere $w_s^b\le e^{b-s}$. With probability at least $d^m$ the first $m$ attempts all hold. Thus $K_s^m w_s^b\le e^{b-s}-d^m<1$ there for $s$ sufficiently close to $b$. Its live mean is one, so the squared-norm integrand is strictly positive on a time interval. For the identity walk the same argument uses holding probability one. This would cover the box and coordinate walks at $T=4$ once their CLTs are established. It gives no general odd-power sign.

## Original dependency audit and proposed order

Before the first implementation pass I traced the types and proof terms of the compiled Lean declarations from [generalJointCLT](Solution.lean#L17), including private project declarations. The historical concentration estimates do not depend on the spatial bound or particle LLN. At that point `recordPredictiveDrift_moment` used both the copy and rational approximation arguments. The proof now uses [deterministic bins](HistoricalBinBound.lean) and rational approximation. It uses neither the particle LLN nor the completed bracket limits. The whole-replacement swap theorem does not enter the exported CLT. The one-attempt swap enters through restricted invariance. Some file imports run in the opposite direction from the proposed proof order. In particular, separate [the geometric shell facts](ShellConsequences.lean#L17) from the driving CLT and [the bounded innovation inequality](RecordSpatialBound.lean#L101) from the spatial bound before moving the drift estimate earlier.

1. On Gaussian rows prove the endpoint and bin estimates, then obtain both completed bracket estimates directly from the drift bound.
2. Test the almost-everywhere trace argument on those rows. Preserve the original comparator target. If the trace refactor is costly, the shorter symmetric increment version already includes both the box and coordinate proposals.
3. Parameterise the event simulation and backward operators together. Recover the original theorem and test the explicit examples above, especially reflection and the ordered redraws for the broader claim.
4. Extend the word estimates to the two-component sampler, then prove the adaptive comparison.

The dependency check used the compiled library and the NSbattle3 G2T, G3, G4 and G6 readings. The [kernel extension](KernelExtension.lean) exports the subsequent proofs.
