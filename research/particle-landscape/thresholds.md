# A marked survival curve from strict historical counts

[Research map](README.md) · [Splitting comparison](splitting.md) · [Variance from one run](inference.md)

**A1 is proved.** On the smooth model [the joint law](../../ParticleJointLaw.lean) covers all four capped reports for bounded Borel marks and any fixed prior-reversible schedule. The [success flag](../../ParticleSuccess.lean) includes first clearance at the cap. The failure bound holds simultaneously over $[0,B]$. [The comparison](../../ParticleHitComparison.lean) is uniform in the level, with the supremum inside the row $L^2$ norm. [G2](../../ParticleGenealogicalInference.lean) gives fitted covariance and studentized contrasts for finite lists of these reports. [G3](../../ParticleG3Inference.lean) gives a positive semidefinite fit and permits completed totals in the same list. A2's path conclusions and A3 remain open.

## Why the literature leads here

[Guyader, Hengartner & Matzner-Løber, Theorem 1 and §3](https://perso.lpsm.paris/~aguyader/files/papers/ghm.pdf) explain both the ideal Poisson benchmark and practical MCMC. [Cérou, Delyon, Guyader & Rousset, Theorem 2.7 and Corollary 2.8](https://doi.org/10.1137/18M1187477) give a terminal unnormalised measure CLT for branching trajectories. Their normalisation makes a direct comparison possible. [Cérou & Guyader, Theorems 3.1–3.3](https://arxiv.org/pdf/1408.6366) analyse adaptive static levels at a fixed surviving fraction. Neither iteration regime supplies the inverse of an interacting static record with surviving ties. The [previous review](../../PARTICLE_SYSTEMS_LITERATURE_REVIEW.md#two-consequences-for-particle-system-theory) used the current clock and continuous live marks for Gaussian moves. The change here is to invert one **strict record count** for each level. It avoids differentiating a Borel live mark on a shell, and accommodates a defective hitting time.

## The row and its observable

Take `M : Model d`, `S : RefreshSchedule M` and `hrev : S.Reversible`. Use `runLaw M.toSamplerData n`, $N=n+2$, and [the scheduled recursion](../../RefreshRows.lean). All attempts in order use the same deleted mass. A uniform parent is chosen from all $N-1$ survivors including ties. Rejection retains its input. Fix $0<B<H<\infty$ and a finite list of bounded Borel $f$, including one. For $0\le b\le B$ put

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

## Quantifiers and conclusions to formalise

1. **A1, finite list.** For each fixed finite list of deterministic pairs $(b_i,f_i)$ as above, repetitions allowed, [the failure bound](../../ParticleSuccess.lean) gives $\Pr(I_B=0)=O_{p,H,B}(N^{-p/2})$ for every positive integer $p$ with constants allowed to depend on $M,S$. Under the row laws the joint root-$N$ errors of the four coordinates converge to the following linear images of **one** centred Gaussian vector. All fixed mixed moments converge. The vector covariance can be singular.

| Statistic | Centre | Limit |
|---|---|---|
| $T_b^N$ | $b$ | $-G_b(1)$ |
| $A_b^N$ | $a_b$ | $a_b G_b(1)$ |
| $L_b^N(f)$ | $m_b(f)$ | $G_b(f)-m_b(f)G_b(1)$ |
| $D_b^N(f)$ | $\pi(C_b f)$ | $a_b G_b(f)$ |

Use $\operatorname{Cov}(G_b(f),G_c(g))=$ `refreshXiCov M S.moves b (cutTest M (r b) f) c (cutTest M (r c) g)`. Equivalently use `S.xiCovMatrix` on the list of cut tests at their own times, then push forward by a deterministic linear map. Define $G_b^N(f)=$ `S.centeredRecord n ω b (cutTest M (r b) f)`. The [uniform approximation](../../ParticleHitComparison.lean) replaces each $G$ on the right by $G^N$ and bounds the difference from its scaled row statistic in $L^2$, tending to zero.

2. **A2, level paths.** First take the continuous bounded base leaves of `RefreshTests`, including $1,L$. The four comparisons already hold in $L^2$ of the supremum over $b\in[0,B]$ for bounded Borel marks. The next step is to deduce one continuous vector limit for the raw paths in $J_1$ and the mesh-$1/N$ polygons uniformly, with convergence of path-supremum moments of all positive integer orders and uniform scaled bias and covariance. The strict inequality makes the path in increasing $b$ right-continuous even on an exceptional stream with repeated thresholds. Use the actual final endpoint on a shortened mesh cell. For Borel leaves extend the **projected cut** packaging first. The current public `ProjectedPathCLT` takes `RefreshTests`. Its proof inputs for fixed records and the moving modulus already allow Borel leaves.

3. **A3, native target and uncapped reports.** For an existing `P : RankPresentation S E` use `P.targetLaw`, `P.targetLive` and `P.mass`. Start with the finite list, replacing $f$ by $f\circ P.\mathrm{encode}$ only in the covariance. Use [mass identity](../../RankMass.lean), [target input coupling](../../RankNativeRows.lean), [target CLT](../../RankNativeCLT.lean) and [moment estimate](../../RankRecordMoments.lean). For either model a genuine uncapped **bounded** survival report can be set to zero if the hit never occurs. All scaled moment conclusions for the bounded reports then transfer by the failure bound, taking $p$ sufficiently large. For an uncapped finite hitting time use a separate finiteness proof for weak convergence, and a tail argument for moments. The identity schedule misses forever whenever there is no initial point inside. Its miss probability is $(1-a_b)^N$. No unconditional real-valued uncapped time theorem can ignore this case.

[The covariance corollaries](../../ParticleClearance.lean) identify the actual scaled time and survival covariances. The survival covariance has a factor $a_b a_c$ relative to the time covariance. [The two-slot expansion](../../ParticleCovariance.lean) also covers mixed entries with totals.

## Proof plan and Lean dependencies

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

This is a tractable bridge from the joint survival theorem to discrete likelihoods. It requires a specified rank refinement, described in [the boundary review](boundaries.md). It does not cover the usual unrefined plateau algorithm or posterior marks that vary inside a step. A uniformly indexed version would permit integration against a finite Stieltjes measure supported away from mass zero. Removing that support restriction needs a separate tail bound.
