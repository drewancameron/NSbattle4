# A marked survival curve from strict historical counts

[Research map](README.md) · [Splitting comparison](splitting.md) · [Variance from one run](inference.md)

**A1 is proved.** On the smooth model [the joint law](../../ParticleJointLaw.lean) covers all four capped reports for bounded Borel marks and any fixed prior-reversible schedule. The [success flag](../../ParticleSuccess.lean) includes first clearance at the cap. The failure bound holds simultaneously over $[0,B]$. [The comparison](../../ParticleHitComparison.lean) is uniform in the level, with the supremum inside the row $L^2$ norm. [G2](../../ParticleGenealogicalInference.lean) gives fitted covariance and studentized contrasts for finite lists of these reports. [G3](../../ParticleG3Inference.lean) gives a positive semidefinite fit and permits completed totals in the same list. [A2 and A3](#quantifiers-and-conclusions) are now proved for fixed reversible schedules, with a separate finiteness premise for genuine uncapped times.

**A1 also holds on the two [clipped Gaussian rows](adaptation.md#proof-obligations-in-dependency-order).** Use [`AdaptiveRule.hitComparison`](../../ParticleAdaptiveHitComparison.lean) for the uniform comparison, and [`commonGaussianReportLaw_with_moments`](../../ParticleAdaptiveReportLaw.lean) to mix capped reports with deterministic-time records, moving cuts, masses and log clocks. The fitted and oracle runs have one limiting law, with the oracle backward covariance including initialization. [Relative survival variance](../../ParticleAdaptiveHitScale.lean) and clearance variance have the same scaled limit. These adaptive results do not include a fitted genealogical covariance or completed totals.

For [raw survivor covariance tuning](adaptation.md#raw-survivor-covariance-tuning) with $\kappa>0$ and identity fallback at singularity, [the joint weak limit](../../ParticleAdaptiveRaw.lean) covers the same finite lists. On $0\le B<H$ the [probability of any miss](../../ParticleAdaptiveRawRows.lean) tends to zero. [The fixed-level moment law](../../ParticleRawVariance.lean) gives all mixed moments, scaled bias and actual covariance. [Clearance and relative survival](../../ParticleRawGrowth.lean) obey the same iterated variance bounds as the physical clocks. No uniform-in-level rate for the original clipping probability is required.

## Why the literature leads here

[Guyader, Hengartner & Matzner-Løber, Theorem 1 and §3](https://perso.lpsm.paris/~aguyader/files/papers/ghm.pdf) explain both the ideal Poisson benchmark and practical MCMC. [Cérou, Delyon, Guyader & Rousset, Theorem 2.7 and Corollary 2.8](https://doi.org/10.1137/18M1187477) give a terminal unnormalised measure CLT for branching trajectories. Their normalisation makes a direct comparison possible. [Cérou & Guyader, Theorems 3.1–3.3](https://arxiv.org/pdf/1408.6366) analyse adaptive static levels at a fixed surviving fraction. Neither iteration regime supplies the inverse of an interacting static record with surviving ties. The [previous review](../../PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#two-consequences-for-particle-system-theory) used the current clock and continuous live marks for Gaussian moves. The change here is to invert one **strict record count** for each level. It avoids differentiating a Borel live mark on a shell, and accommodates a defective hitting time.

## The row and its observable

Take `M : Model d`, `S : RefreshSchedule M` and `hrev : S.Reversible`. Use `runLaw M.toSamplerData n`, $N=n+2$, and [the scheduled recursion](../../RefreshRows.lean). All attempts in order use the same deleted mass. A uniform parent is chosen from all $N-1$ survivors including ties. Rejection retains its input. Fix $0\le B<H<\infty$ and a finite list of bounded Borel $f$, including one. For $0\le b\le B$ put

$$
a_b=e^{-b},\quad C_b f=1_{\{z<a_b\}}f,\quad
\mu_b f=\pi(C_b f)/a_b,\quad m_b(f)=\mu_b f .
$$

Here $z$ is prior mass, so the threshold can be implemented by comparing likelihoods with $\ell(a_b)$ for interior $b$. Use strictly larger likelihood. A tie exactly at that threshold is still outside. Let $q_k$ be `S.currentMass n ω k`. Take the **first** $k\ge0$ with $q_k<a_b$, including $k=0$. Let $J_b$ be that index capped at $K=\lfloor NH\rfloor$, and keep a separate success bit $I_b=1_{\{q_K<a_b\}}$. Equivalently search the finite list $0,\ldots,K$ and return $K$ on failure. This is measurable, handles $K=0$ and distinguishes success at $K$. Set

$$
T_b^N=J_b/N,\quad A_b^N=(1-1/N)^{J_b},\quad
L_b^N(f)=\text{live mean immediately after }J_b,\quad
D_b^N(f)=A_b^N L_b^N(f).
$$

These formulas also specify the fallback. They do not give a finite-sample unbiasedness claim. At $b=0$ every physical mass is less than one. The time is zero, $A=1$ and the marks reduce to the iid prior mean.

## Quantifiers and conclusions

1. **A1, finite list.** For each fixed finite list of deterministic pairs $(b_i,f_i)$ as above, repetitions allowed, [the failure bound](../../ParticleSuccess.lean) gives $\Pr(I_B=0)=O_{p,H,B}(N^{-p/2})$ for every positive integer $p$ with constants allowed to depend on $M,S$. Under the row laws the joint root-$N$ errors of the four coordinates converge to the following linear images of **one** centred Gaussian vector. All fixed mixed moments converge. The vector covariance can be singular.

| Statistic | Centre | Limit |
|---|---|---|
| $T_b^N$ | $b$ | $-G_b(1)$ |
| $A_b^N$ | $a_b$ | $a_b G_b(1)$ |
| $L_b^N(f)$ | $m_b(f)$ | $G_b(f)-m_b(f)G_b(1)$ |
| $D_b^N(f)$ | $\pi(C_b f)$ | $a_b G_b(f)$ |

Use $\operatorname{Cov}(G_b(f),G_c(g))=$ `refreshXiCov M S.moves b (cutTest M (r b) f) c (cutTest M (r c) g)`. Equivalently use `S.xiCovMatrix` on the list of cut tests at their own times, then push forward by a deterministic linear map. Define $G_b^N(f)=$ `S.centeredRecord n ω b (cutTest M (r b) f)`. The [uniform approximation](../../ParticleHitComparison.lean) replaces each $G$ on the right by $G^N$ and bounds the difference from its scaled row statistic in $L^2$, tending to zero.

2. **A2, level paths.** Use [`levelPathCLT S F hrev hB hH`](../../ParticleLevelPath.lean) with `F : Fin a → LevelTest d`, $0\le B<H$ and bounded Borel marks. Each coordinate chooses one row of the table. One [continuous Gaussian law](../../ParticlePathLaw.lean) gives vector $J_1$ convergence of the raw paths and uniform weak convergence of the polygons. The mesh $1/N$ is in $b$ and includes the actual last endpoint $B$. Both versions have all mixed evaluation and path-supremum moments. [`level_bias_covariance`](../../ParticlePathScale.lean) gives uniform root-$N$ bias convergence to zero and convergence of $N$ times the actual covariance uniformly in both level arguments, also when interpolating the original observations.

   [`scheduledRecordCutPathCLT`](../../ParticleBorelPath.lean) covers Borel fixed records and moving strict cuts on a closed horizon. [`jointPathCLT`](../../ParticleJointPath.lean) mixes them with all four capped coordinates and [completed signed totals](totals.md#t2-paths-native-covariance-and-stopping) on $[0,B]$. Each covariance slot uses its own endpoint. The level comparison still needs the strict gap $B<H$. The [finite jump expansion](../../ParticleLevelRaw.lean) counts coincident jumps together. At equality the physical cut still fails, so the path has the right-hand value. The [modulus](../../ParticleLevelModulus.lean) uses the two moving cuts at $f$ and one with continuous coefficients. [Supremum moments](../../ParticleLevelMoments.lean) use the depth-one bound before taking the level supremum.

3. **A3, native target.** For `P : RankPresentation S E` the [finite-list theorem](../../ParticleTargetLaw.lean) uses `P.targetLaw`, target values and centres. Only the covariance pulls back the marks. [`P.targetHit_first` and `P.targetHitSuccess_iff`](../../ParticleTargetHit.lean) apply on every target stream, including success at the cap. [`P.target_simultaneous_failure_bound`](../../ParticleTargetRows.lean) controls all levels through $B$. [`nativeJointCLT`](../../ParticleTargetCovariance.lean) uses the target prior, mass and kernels directly. Supply `realizes_targetAttemptKernel P` or a realization of the specified kernels. For this formula any ordinary record must vanish where `r t ≤ P.mass y`. Thresholds and totals automatically qualify.

   **General score laws.** [P2](boundaries.md#p2-transfer-with-agreement-on-a-set-of-full-probability) removes the pointwise presentation assumption for iid initialization. [`P.targetHit_first`](../../ParticleConullPathHit.lean) distinguishes strict success at the cap from a miss. [`P.nativeJointPathCLT`](../../ParticleConullPathJoint.lean) combines all four strict level reports with exact completed totals on $[0,B]$, $0\le B<H$. Use [`P.nativeJointPath_bias_covariance`](../../ParticleConullPathJoint.lean) for the two original-scale limits. The rank cut can split an atom of the score law. A score-only cut at that level has different semantics.

   **Uncapped reports.** [`uncappedJointCLT`](../../ParticleUncappedLaw.lean) and [`targetUncappedJointCLT`](../../ParticleUncappedTarget.lean) include survival, conditional mean and weighted mean, with zero returned if the strict hit never occurs. For these bounded reports the [difference of the root-$N$ errors](../../ParticleUncappedMoments.lean) is $O(N^{-1/2})$ in every fixed integer $L^p$, $p\ge1$. The mixed moments, scaled bias and covariance therefore transfer. The horizon in this statement supplies a deterministic comparison cap beyond all given levels. The search itself is infinite.

   **Original Gaussian walk.** [`Moderate.gaussian_uncappedWeak M hH Q`](../../ParticleModerateClear.lean) handles the full list including time. The maximum rank decreases to zero almost surely on each fixed row. [The occupation bound](../../ParticleModerateClearBound.lean) is localized below each fixed outer mass less than one. It does not imply unconditional time moments. [The strict count also satisfies a moderate-deviation principle](boundaries.md#moderate-deviation-bounds) at each fixed positive log level.

   For a **time** coordinate use `uncappedWeak` or `targetUncappedWeak` with almost sure clearance for each requested time on every row. These give the first strict index divided by $N$ and joint weak convergence. The corresponding native versions are `nativeUncappedJointCLT` and `nativeUncappedWeak`.

   **Time moments.** For each time slot assume also $\sup_N\|J/N^2\|_{L^p}<\infty$ for every positive integer $p$, with $J$ the uncapped first strict index. The reported time is still $J/N$. Under the almost sure clearance premise, `uncappedStatistic S q n ω / population n` equals $J/N^2$ almost surely. The target hypothesis uses `targetUncappedStatistic` under `P.targetLaw n`. [`uncappedTimeJointCLT`](../../ParticleUncappedTime.lean) and [`targetUncappedTimeJointCLT` and `nativeUncappedTimeJointCLT`](../../ParticleTargetTime.lean) then give joint mixed moments, scaled bias and actual covariance including the times. On a miss at the comparison cap the scaled cutoff error is at least $\sqrt N(r_b-r_H)$. Its fourth power absorbs the factor $N^2$ in the index bound. Hölder's inequality gives a root-$N$ discrepancy of order $N^{-1/2}$ in every fixed integer $L^p$. The [one-attempt mirror](../../ParticleMirrorUncappedJoint.lean) meets this condition automatically for time entries through $\log 2$, by almost sure clearance by event $N^2$.

   **Why finiteness matters.** For [pure copying](../../ParticleUncappedCopy.lean), [`pureCopy_miss_exact M n hb`](../../ParticleUncappedCopyExact.lean) gives
   $$
     \Pr(\text{no strict clearance ever})=(1-a_b)^N,\qquad b\ge0.
   $$
   No initial point inside precludes clearance. While both kinds of labels coexist, one event raises the inside count in conditional expectation by at least $1/(N-1)$. Boundedness of the count rules out permanent coexistence almost surely. The miss probability is positive at every $b>0$. The search function's numerical zero on that event cannot represent an actual time.

[The covariance corollaries](../../ParticleClearance.lean) identify the actual scaled time and survival covariances. The survival covariance has a factor $a_b a_c$ relative to the time covariance. [The two-slot expansion](../../ParticleCovariance.lean) also covers mixed entries with totals.

## Proof and Lean dependencies

**Count at the exact first hit.** Write $R_t^N(h)=$ `S.recordAt n ω t h`. [`S.one_le_recordAt_strictCut_iff`](../../RefreshRank.lean#L83) already gives $R_t^N(C_b1)\ge1\iff q_{\lfloor Nt\rfloor}<a_b$, even with fractional interpolation. On success all prior deletions were outside. Use [`S.mass_deleted_succ` and `S.recordMean_eq_liveMean_add_deleted`](../../RefreshRecords.lean) at the grid time to get **exactly**

$$
R_{T_b^N}^N(C_b1)=1,\qquad R_{T_b^N}^N(C_b f)=L_b^N(f).
$$

This does not select $N$ records at the *current maximum* by a strict cut. That different operation omits boundary labels. Here the external threshold has already been cleared.

**Centre and modulus.** From the prior-plus-inflow formula the record centre $F_b(t,f)$ equals $\pi(C_b f)+\int_0^t \mu_s(C_b f)\,ds$. For $t\le b$ it is $e^{t-b}m_b(f)$, and for $t\ge b$ it is $m_b(f)+\int_b^t\mu_s f\,ds$. For the constant one the second branch is $1+t-b$. Thus the slope of the count is at least $e^{-B}$ on $[0,H]$. Uniformly over $b$, the marked centre differs from $m_b(f)(1+t-b)$ by at most $C\|f\|_\infty |t-b|^2$. Indeed nested conditioning gives $|\mu_s f-\mu_b f|\le2\|f\|_\infty(1-e^{-|s-b|})$. Only this Lipschitz estimate is needed.

**Localise.** Failure implies a fixed downward count error at $K/N$ for the last level $B$, eventually at least $(H-B)/2$. Apply [`S.centeredRecord_sup_moment`](../../RefreshSourceBound.lean) and Markov's inequality. On success $\sqrt N|T_b^N-b|$ is bounded by $e^B$ times the fixed-test fluctuation supremum. For the whole interval use the depth-one word bound with finitely many scaled leaves and one, `S.wordOrbitRecord_uniform_order`. On failure absorb the deterministic $O(\sqrt N)$ scaled bounds by a higher moment of the last count. These bounds also give uniform integrability of any required fixed power.

**Substitute random times.** For A1 use [`S.fixedRecord_timeModulus_lpNorm`](../../RefreshMovingModulus.lean) for each deterministic cut test. For A2 the fluctuation at time $T$ with cut at $b$ differs from the one at $b$ by at most the change of cut at $T$ plus the diagonal moving-cut time modulus. Localise first to $|T-b|<\eta$, then use `S.movingCut_parameter_lpNorm` and `S.movingCut_timeModulus_lpNorm`, row limit before $\eta\downarrow0$. Remove the complement by fourth moments. For the supremum measurability proof use a countable dense set plus endpoints and right-continuity, or majorise by these measurable moduli and prove measurability separately.

**Finish.** Taylor-expand the count identity and then the marked identity. The sign for time is negative. Uniformly in $0\le j\le K$, $|(1-1/N)^j-e^{-j/N}|=O_H(1/N)$. Multiplication cancels the live time-shift term. Apply the [fixed Borel record law](../../RefreshRecordPathCLT.lean) or [joint cut law](../../RefreshRecordCutMoments.lean) and uniform integrability. For $f=1$ the live limit is zero and the weighted limit equals the probability limit. Allowing $b=H$ with this cap would clip positive time errors. Test explicitly that $B<H$ survives the Lean statement.

## A consequence for evidence on plateaus

Under a sampler with continuous auxiliary rank, let the *payoff* $g$ be a nonnegative decreasing step function of rank, $g=c_0+\sum_i c_i1_{\{z<a_i\}}$ with $c_i\ge0$. Take $0<a_i<1$, $b_i=-\log a_i<H$. Use exact widths $v_{j-1}-v_j$, $v_j=e^{-j/N}$, and a post-event remainder $v_K L_K(g)$. On success at the deepest cut, the total is exactly $c_0+\sum_i c_i v_{J_{b_i}}$. All deletions before each clearance, including the clearing event, are outside that cut. Every subsequent live cloud stays inside. Telescoping gives the identity with no per-event approximation. The centre is $\pi g$, the fluctuation limit is $\sum_i c_i a_i G_{b_i}(1)$, and the same higher-moment argument controls misses. Replacing $v_j$ by the product weights changes the statistic at order $1/N$ on this horizon.

[P1](boundaries.md#p1-finite-states-with-a-persistent-uniform-coordinate) proves this reduction in Lean for a finite prior with a persistent uniform coordinate. [`finiteStateClockCLT`](../../ParticlePlateauLaw.lean) permits signed state marks, including different marks on tied states. Every nonzero jump in the mark list must occur strictly before $H$ in clock time. The [completed-total law](../../ParticlePlateauEvidence.lean) itself works for any $H\ge0$. Evacuating a whole plateau uses another event law. Extending the clock formula to a Stieltjes integral down to mass zero would require a tail estimate.
