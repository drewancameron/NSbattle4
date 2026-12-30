# Gaussian limits for bounded totals under exact shared sections

**30 December 2026.** The mathematical argument below proves the Gaussian law for the original completed total with a general exact shared section. It includes the random cut, tied survivors, both strict searches, joint moments and posterior ratios. The variance includes the response to the live cloud.

**Lean status.** [Joint weak convergence](../../ParticleSectionJointReports.lean) holds for bounded completed totals and posterior averages at any common measurable consistent index. For the actual moments of posterior averages assume a nonnegative score with positive mean. [Scaled bias and covariance](../../ParticleSectionMeanSquareStops.lean) hold when each fixed index error has probability $o(1/N)$. Under the upper-tail condition below, Lean proves [all mixed moments](../../ParticleSectionHigherLaw.lean) and [equation (6) in every finite positive order](../../ParticleSectionHigherError.lean). Both strict searches satisfy both conditions. [Growing pools](../../ParticleSectionHigherPool.lean) have a separate sufficient rate for each degree in §6. [Public calls](section-gaussian-lean.md#higher-mixed-moments) · [Contracts](SectionHigherTargets.lean) · [Examples](CheckExtensions.lean#L5026)

[Sampler and previous bounds](section-laws.md) · [Source estimate](section-noise.md) · [Growing pools](growing-laws.md) · [Handoff](next-session.md)

## Statement and variance

Use the direct sampler in [the section guide](section-laws.md#sampler-and-hypotheses). Assume a probability law $\pi$, a measurable rank $z$ uniform on $[0,1]$, Markov kernels satisfying $\pi(dx)D(x,dw)=\eta(dw)Q_w(dx)$ and an atomless rank under every $Q_w$. A standard Borel state space suffices for the stopping and reporting statements. Use the measurable implementation `Shared.Draws` or the direct law satisfying `Growing.SectionRun`. Start with $N=n+2$ independent draws from $\pi$. At the current maximum $a$ choose a fresh uniform order to delete one label, then a uniform survivor including ties. From that parent draw the auxiliary once and draw exactly on the strict section, retaining the parent on a null section.

Write $C_a g=1_{\{z<a\}}g$ and $p_w(a)=Q_w(C_a1)$. The exact transition is
$$
 K_a g(x)=\int D(x,dw)
 \begin{cases}
 Q_w(C_a g)/p_w(a), &p_w(a)>0,\\
 g(x), &p_w(a)=0.
 \end{cases}
$$
Use $T_a g=C_a K_a g$. Put $r(s)=e^{-s}$ and $I_s g=\pi C_{r(s)}g/r(s)$. Strict balance gives $\pi T_a g=\pi C_a g$. For bounded measurable $g$, the primitive $a\mapsto\pi C_a g$ is $\|g\|_\infty$-Lipschitz. At $a=r(s)$ let $\tau_s g$ be its derivative when it exists. Use the limit of the left difference quotients along steps $1/m$, with zero where the sequence does not converge, to make a measurable choice. Set

$$
A_s g=T_{r(s)}g-(\tau_s g) C_{r(s)}1,\qquad
D_s g=T_{r(s)}g-C_{r(s)}g .
$$

Here $D_s$ denotes a difference of operators. The kernel $D(x,dw)$ is used only inside $K_a$. For horizon $h\ge0$ define
$$
P_s=\int_s^h B_u\,du,\qquad B_s=e^{-s}D_s f+A_sP_s,\qquad
G_s=e^{-s}f+P_s,\quad 0\le s\le h .
$$
All integrals of marks are pointwise in $x$. For this particular primitive $\tau_s P_s=0$ at every time. Thus $A_s P_s=T_{r(s)}P_s$. The [support argument](#the-shell-of-the-response-primitive) below also gives a direct construction without differentiating general marks. For any two bounded measurable marks define the bilinear form
$$
V_h(f,g)=\operatorname{Cov}_\pi(G_0^f,G_0^g)
  +\int_0^h \big[I_s(G_s^fG_s^g)-I_s G_s^f\,I_s G_s^g\big]\,ds .
$$

For label $d_{i+1}$ deleted at event $i+1$ write $x_{d_{i+1}}$ for its value just before deletion. With $m_j(f)$ the live mean after $j$ replacements and $w_j=e^{-j/N}$, [the completed total](../../ParticleLocationRead.lean) is
$$
T^N_j(f)=\sum_{i<j}(w_i-w_{i+1})f(x_{d_{i+1}})+w_j m_j(f).
$$
This includes the initial empirical mean at $j=0$. Let $J_N$ be any measurable nonnegative integer index with $J_N/N\to h$ in probability. For each bounded measurable $f$,
$$
\sqrt N\big(T^N_{J_N}(f)-\pi f\big)\ \Longrightarrow\
\mathcal N(0,V_h(f,f)).
$$
The limit permits variance zero. A common index gives the corresponding joint law for every fixed finite list by linearity. If $J_N\le \lfloor NH\rfloor$ except with probability smaller than every inverse power of $N$ for some fixed $H>h$, all polynomial moments converge. In particular the signed scaled bias tends to zero and $N$ times the actual covariance tends to $V_h$.

For the strict stop assume bounded measurable $L\ge0$ and $\{L>0\}=\{z<a_0\}$ almost surely, $0<a_0\le1$. At fixed $\delta>0$, use the unique crossing $h$ of
$$(1+\delta)\pi C_{r(s)}L-\delta\pi L=0.$$
The empirical gap after replacement $j$ is $(1+\delta)w_jm_j(L)-\delta T_j^N(L)$. Use the first $j\ge1$ with strictly negative gap, returning index zero if none exists. The conclusions also hold for the first such $j$ through $\lfloor Nb_N\rfloor$ inclusive, returning that last index on a miss, whenever $b_N$ eventually exceeds $h$ by a fixed positive margin. For a bounded measurable $u$, write $b=\pi(Lu)/\pi L$. The posterior $T^N_{J_N}(Lu)/T^N_{J_N}(L)$, with zero on a zero denominator, centred at $b$ and multiplied by $\sqrt N$, has limiting Gaussian variance $V_h(c,c)$ with $c=L(u-b)/\pi L$, including the same scaled moment conclusions. A carried uniform handles score atoms under the conditional rank hypothesis on the augmented state. All centres are then physical prior integrals.

## 1. Inputs on the actual labelled history

Fix $H<\infty$, $H\ge h$, and $k=\lfloor NH\rfloor$. Write $r_i=(N/(N+1))^i$, $I_i^N g=\pi C_{r_i}g/r_i$, and define
$$
F_i(g)=N\pi g+\sum_{p<i} I_p^N g,\quad
X_i(g)=\frac{R_i(g)-F_i(g)}{\sqrt N},\quad
U_i(g)=\sqrt N\{p_i(g)-I_i^N g\}.
$$
$R_i$ is the initial sum plus births, equivalently all live labels and past deaths with multiplicity. $p_i$ averages the next birth conditional on all completed events, before the fresh order. Write $m_i$ for the live mean and $\xi_{i+1}(g)=g(\text{birth}_{i+1})-p_i(g)$. With
$$
Z_i(g)=X_0(g)+N^{-1/2}\sum_{p<i}\xi_{p+1}(g)
$$
we have $X_j=Z_j+N^{-1}\sum_{i<j}U_i$ exactly. For each deterministic bounded measurable unit mark, [`SectionRun.root`](../../ParticleSectionRoot.lean) bounds the maximum of $|X_i(g)|$, $|U_i(g)|$ and $\sqrt N |a_i-r_i|$ through $k$ by $C_H(1+v)$ off probability $14e^{-v}$, $v\ge0$. Here $a_i$ is the actual maximum live rank. The constant is uniform in the deterministic mark. It follows that all finite moments of each maximum are uniformly bounded. This does not take a supremum over arbitrary marks. In particular at each deterministic $i$,
$$
\sqrt N\,|m_i(g)-I_i^N g|\le |X_i(C_{r_i}g)|+|X_i(C_{r_i}1)|
$$
by [the nested mask estimate](../../ParticleSectionTrim.lean) (`PastOrdered.mask_error`) and [`fluid_below`](../../ParticleSectionFluid.lean). Both right-hand marks are deterministic at that $i$. Their bounds are uniform in $i$.

The [variance-sensitive family estimate](../../ParticleSectionFamily.lean) controls $Z_i$ simultaneously through $k$. For any finite, nonempty deterministic indexed family of $m$ unit marks with $\pi g^2\le s^2$, outside probability $3e^{-t}$, $t>0$,
$$
\max_{i\le k,g}|Z_i(g)|\le C_H\big(\sqrt{s(\log m+t)}+(\log m+t)/\sqrt N\big).
$$
This uses the observed sum of squares. The maximal estimate includes the initial empirical sum. The proof of [`SectionRun.quiet_root`](../../ParticleSectionRoot.lean) uses this estimate at each dyadic resolution.

Choose the measurable left endpoint $q_i=\lfloor N^2a_i\rfloor/N^2$, including the final endpoint at one. By [the mesh and shell bound](../../ParticleSectionGrid.lean) and [the prediction estimate](../../ParticleSectionDrift.lean), for any fixed $P>0$ we may work outside probability $O_{H,P}(N^{-P})$ with
$$
\max_{i\le k}|q_i-r_i|\le w_N=C_{H,P}\log(N)/\sqrt N,\qquad
|Np_i(g)-R_i(T_{q_i}g)|\le C_{H,P}\log N .
$$
The second bound is simultaneous over all unit marks. Enlarging $C_{H,P}$ gives
$$|Nm_i(g)-R_i(C_{q_i}g)|\le C_{H,P}\log N .$$
Indeed the strict record below $a_i$ omits only the live ties. Moving the strict cutoff to $q_i$ costs at most the record of the cell strip, bounded by twice the cell weight sum. These statements retain boundary parents and count every copy.

The [quadratic estimate](../../ParticleSectionFlat.lean) gives, for $i\le k$ and $a\in[0,1]$,
$$
\left|F_i(C_a g)-\frac N{r_i}\pi C_a g\right|
\ \vee\
\left|F_i(T_a g)-\frac N{r_i}\pi C_a g\right|
\le Ne^{2H}|a-r_i|^2 .
$$
The density of $F_i$ is exactly $N/r_i$ below $r_i$. Above it the missing terms have total deficit at most $N((a-r_i)/r_i)^2$ under a unit mark. Consequently, simultaneously over unit marks and $i\le k$,
$$
U_i(g)= X_i(T_{q_i}g)+\frac{\sqrt N}{r_i}\,\pi(C_{q_i}-C_{r_i})g
         + O_{H,P}(\log^2 N/\sqrt N). \tag{1}
$$
The same equality holds with $\sqrt N(m_i(g)-I_i^Ng)$ and $C_{q_i}$ in place of $U_i(g)$ and $T_{q_i}$. For $g=1$, the left side is zero and $T_a1=C_a1$.

## 2. Small changes of the terminal test

This is the point at which a uniform root-scale bound for individual marks alone would be insufficient. We show that changing a terminal cutoff by $O(w_N)$ inside a centred record costs $o(1)$ even when the cutoff is selected from the row.

Take polynomially many deterministic unit marks $g$, each with $\pi|g|\le M\log N/\sqrt N$ for fixed $M\ge0$. The marks can change with $N$. We claim
$$\max_{g,\ j\le k}|X_j(g)|\longrightarrow0\quad\text{in every fixed finite }L^p. \tag{2}$$

At depth $d$, prepend $d$ grid operators $T_a$ to any of the marks. Each resulting word $u$ satisfies $\pi u^2\le\pi|u|\le\pi|g|$ by [positivity and strict balance](../../ParticleSectionSparse.lean). Write $s^2=M\log N/\sqrt N$. The number of indices is at most $N^{C'}(N^2+1)^d$ for fixed $C'$. Apply the family estimate with excess $t+d$ and log-cardinality budget $(d+1)\alpha$ including that excess, where $t=P\log N$ and $\alpha$ dominates the sum of the logarithms of the original family size and grid size, plus $t+1$. We may take $\alpha=A\log N$ for fixed large enough $A$. [Summing over depths](../../ParticleSectionLocalFamily.lean) costs at most $6e^{-t}$. With $B$ the historical mesh budget at excess $t$, put
$$
R=2\sqrt{(1+4/(N-1))^k(2Ns+\alpha)\alpha}+4\alpha .
$$
Then $|Z_j(u)|\le(d+1)R/\sqrt N$ for all $j+d\le k$. Together with the cut and mesh bounds the failure probability is at most $22e^{-t}$. Use the explicit strip width $w=(1/N)^2+(3C_H(1+t)\sqrt N+1)/N$.

For the integral term in (1) **hold the word fixed throughout its own sum**. Each rank belongs to at most $2+2Ne^H w$ strips $|z-r_i|\le w$, since $r_i-r_{i+1}=r_{i+1}/N\ge e^{-H}/N$ for $i<k$. Hence [the overlap bound](../../ParticleSectionOverlap.lean) gives
$$
\sum_{i<j}\frac1{r_i}\int_{|z-r_i|\le w}|u|\,d\pi
 \le e^H(2+2Ne^H w)s^2 .
$$
Only the next record term $X_i(T_{q_i}u)$ needs a different word at every summand. These words all belong to the next depth. Taking the maximum of the strip integrands separately at each summand would lose the estimate.

For $E_{j,d}=\max_u\sqrt N |X_j(u)|$ at depth $d$, the [one-step estimate](../../ParticleSectionLocalDrift.lean) and [record recursion](../../ParticleSectionLocalRecord.lean) give
$$
E_{j,d}\le (d+1)L_N+\frac1N\sum_{i<j}E_{i,d+1},\qquad j+d\le k,
$$
$$
L_N=R+k\left((1+5B)/N+e^{2H}w^2\right)+e^H(2+2Ne^H w)s^2 .
$$
Induction on $j$ gives $E_{j,d}\le(d+1)L_N(1+2/N)^j$, since $d+2\le 2(d+1)$. This is the sharper analytical recursion. The [Lean proof](../../ParticleSectionLocalRecord.lean) adds the nonnegative terms $E_{i,1}+L_N$ inside the sum to reuse [the earlier recursion](../../ParticleSectionRecurrence.lean). Its [finite bound](../../ParticleSectionLocal.lean) uses $e^{5H}$ at depth zero. Now $R/\sqrt N=O_{H,A}(\sqrt{s\log N}+\log N/\sqrt N)$, $B=O_{H,P}(\log N)$ and $w=O_{H,P}(\log N/\sqrt N)$. The last two terms of $L_N/\sqrt N$ are $O_{H,P,M}(\log^2 N/\sqrt N)$. Thus the [radius vanishes after division by the square root of the population](../../ParticleSectionLocalRate.lean). [`SectionRun.small_tests`](../../ParticleSectionSmallTests.lean) gives $o(N^{-p})$ failure probability for every fixed positive error and every natural $p$. To obtain (2) in $L^r$ for $0<r<\infty$, choose an integer $p>r/2$. On the exceptional set bound $|X_j|$ by $2(N+k)/\sqrt N$. The contribution to the $r$th moment vanishes. Outside it the moment is at most the fixed error to power $r$, and this error can be arbitrarily small. The passage to every finite moment is analytical. [The Lean comparison](../../ParticleSectionReplace.lean) uses the finite family estimate at excess $3\log N$ for the two cut changes in (3).

In particular take any deterministic unit marks $g_i$ and $b_i\in[0,1]$ with $|b_i-r_i|\le C/N$. For each $i$ include the grid endpoints $q$ within $2w_N$ of $b_i$, and the marks $(T_q-T_{b_i})g_i/2$ or $(C_q-C_{b_i})g_i/2$. The [strip proof](../../ParticleSectionSparseStrip.lean) supplies a common envelope, which suffices for the individual prior bounds in (2). With $\ell,v$ the clipped ends of the interval and $u=1_{\{\ell\le z<v\}}$, use $\min(1,u+T_v u)$, of integral at most $2(v-\ell)$. Indeed inside both masks the operator difference is at most $2K_v u$ before division by two. A changing mask costs at most one on the strip. Hence the two changes
$$X_i((T_{q_i}-T_{b_i})g_i),\qquad X_i((C_{q_i}-C_{b_i})g_i) \tag{3}$$
vanish in every fixed finite $L^p$, uniformly in the deterministic choices. The same holds for one deterministic time varying within a cell, with no uncountable union over times.

For the deterministic response, [`S.replace_cut`](../../ParticleSectionReplace.lean) bounds the probability of either error exceeding a fixed positive threshold by $N^{-2}$ for all sufficiently large populations. It compares the **actual** cut with $b_i$ by way of its grid cell, retaining the tied labels. One population threshold works for every deterministic choice of the event, mark and reference cut. The exceptional event can depend on those choices.

## 3. Linearisation at a deterministic time

Write $i=\lfloor Ns\rfloor$ for $0<s<h$ and $X_N(s,g)=X_i(g)$, with the analogous notation for $U,Z$. Here $r_i=r(s)+O_H(1/N)$, by the geometric clock estimate. For any fixed unit mark $g$ and any time at which the primitive is differentiable at $r(s)$,
$$
U_N(s,g)-X_N(s,A_sg)\longrightarrow0 \quad\text{in } L^2 . \tag{4}
$$
Indeed use (3) with $b_i=r(s)$ and use (1) first on $g$, then on $1$. The latter gives
$$
\sqrt N(q_i-r_i)/r_i=-X_N(s,C_{r(s)}1)+o_{L^2}(1).
$$
The derivative replaces $\pi(C_{q_i}-C_{r_i})g$ by $(q_i-r_i)\tau_sg$. To check the error in $L^2$, both endpoints tend to $r(s)$ in probability. The corresponding deterministic difference quotients about $r(s)$ have errors bounded by two and tending to zero, taking error zero when the endpoint equals $r(s)$. Both rank displacements multiplied by $\sqrt N$ have uniformly bounded fourth moments by the root estimate. Apply Cauchy–Schwarz. All deterministic bounds used off the good events are $O_H(\sqrt N)$, so $P$ can be chosen to absorb these events. This proves (4).

For the drift in the total we have the stronger cancellation
$$
\sqrt N\{p_i(f)-m_i(f)\}=X_N(s,D_s f)+o_{L^2}(1) . \tag{5}
$$
Subtract the two versions of (1) at the same endpoint, then apply (3). The derivative of the primitive of $f$ is unnecessary in (5). [The finite-row cancellation](../../ParticleSectionCancel.lean) also works directly at the unrounded maximum.

For completeness, (4) extends to any bounded jointly measurable family $g_s$ continuous in the supremum norm, at almost every time. The completed total admits a direct argument below. To see this, choose a countable dense subset of its image. Remove the null sets for their primitive derivatives, using that $s\mapsto e^{-s}$ has Lipschitz inverse on this compact range. Every difference quotient at a fixed rank is a linear functional of norm at most one. Convergence thus extends to the closure. This also gives linearity of the shell values on any finite combination needed at those times. The uniform second moment bounds for $U_N(s,g_s)$ and $X_N(s,A_sg_s)$ follow by rescaling the deterministic test at each $s$ **before** taking expectations. The same argument with the trim estimate applies to (5). Both errors therefore tend to zero in integrated $L^2(ds\,d\Pr_N)$ by dominated convergence. No regularity of conditional shell means as functions of rank is assumed.

## 4. A backward response for the completed total

### The shell of the response primitive

The completed total needs only the case $g=P_s$ of (4). We prove $U_N(s,P_s)-X_N(s,T_{r(s)}P_s)\to0$ directly. For $s\le u\le h$, every summand defining $B_u$ vanishes on $z\ge r(u)$. If $|B|\le K$, then $P_s=0$ on $z\ge r(s)$. On $z<r(s)$ a nonzero integrand requires
$$
e^{-h}(u-s)\le r(s)-r(u)<r(s)-z.
$$
Thus $|P_s(x)|\le K e^h (r(s)-z(x))_+$. For any $a,r\in[0,1]$ with $r\ge r(s)$ the integrand on the strip between $a$ and $r$ is bounded by $K e^h|a-r|$. The uniform rank law gives
$$
\big|\pi(C_a-C_r)P_s\big|\le K e^h|a-r|^2.
$$
At $r=r(s)$ this gives a zero left derivative. The integral is constant to the right, even at $r(0)=1$. [Lean proves the two-sided derivative](../../ParticleSectionPrimitiveShell.lean) at every $s\in[0,h]$. At $r=r_i\ge r(s)$ the [same strip estimate](../../ParticleSectionResponseEdge.lean) applies directly to the realised cut. The [prediction comparison](../../ParticleSectionResponseLocal.lean) applies the unrounded version of (1) at this maximum, then uses the strip bound and (3). The original mark uses (5), so neither step requires regular shell means.

### Constructing the solution

[Lean iterates](../../ParticleSectionPrimitivePicard.lean) the equation for $B$ with forcing $e^{-s}D_s f$ and integral term $T_{r(s)}\int_s^h B_u\,du$. The section operator has supremum norm at most one. The successive differences starting at zero have bounds $2\|f\|_\infty (h-s)^k/k!$ for $k\ge0$. The limit is jointly measurable and bounded by $2\|f\|_\infty e^h$. The [same iteration on differences](../../ParticleSectionPrimitiveUnique.lean) gives uniqueness on the interval. Every solution has the strict support just used. This shows that the equation with $A_s$ and the one with $T_{r(s)}$ give the same solution.

At each iteration the integrand already has strict support, so the integrated iterate has zero shell derivative as well. Thus iteration with $A_s$ from zero gives the same sequence. Linearity of the equation with $T_{r(s)}$ and uniqueness imply linearity in $f$. For the constant mark $D_s1=0$ and $G^1_s=e^{-s}$.

Let $k_h=\lfloor Nh\rfloor$. With $w_i=e^{-i/N}$, [the exact-width decomposition](../../ParticleSectionDiscount.lean) gives
$$
\sqrt N\{T^N_{k_h}(f)-\pi f\}
=X_0(f)+\frac1{\sqrt N}\sum_{i<k_h}w_{i+1}\xi_{i+1}(f)
+\frac1N\sum_{i<k_h} w_{i+1}\sqrt N\{p_i(f)-m_i(f)\}
+O(\|f\|_\infty/\sqrt N).
$$
For a unit mark the last error is at most $2/\sqrt N$ on every stream. By (5) the drift sum is $\int_0^h e^{-s}X_N(s,D_s f)\,ds+o_{L^2}(1)$. Replacing weights costs $O_H(1/N)$ in $L^2$ by the uniform per-time bounds. The omitted last partial cell has the same order.

The [finite backward identity](../../ParticleSectionBackward.lean) fixes the event indexing. For each deterministic $s$, the completed sum in $X_N(s,B_s)-Z_N(s,B_s)$ uses exactly $i$ such that $(i+1)/N\le s$. Integrate in $s$, exchange the finite sum and the integral, and use linearity of the record and conditional predictions to obtain
$$
\int_0^h [X_N(s,B_s)-Z_N(s,B_s)]\,ds
=\frac1N\sum_{i<k_h} U_i(P_{(i+1)/N}).
$$
The right side differs from $\int_0^h U_N(s,P_s)\,ds$ by $o_{L^2}(1)$. Indeed $P$ is Lipschitz in supremum norm and the root estimate applies to every deterministic difference after normalisation. By (4) this integral is $\int_0^h X_N(s,A_sP_s)\,ds+o_{L^2}(1)$. Subtract this last term, using $B_s-A_sP_s=e^{-s}D_s f$. It follows that
$$
\int_0^h e^{-s}X_N(s,D_s f)\,ds
=\int_0^h Z_N(s,B_s)\,ds+o_{L^2}(1)
=X_0(P_0)+\frac1{\sqrt N}\sum_{i<k_h}\xi_{i+1}(P_{(i+1)/N})+o_{L^2}(1).
$$
The last equality again uses only a finite sum and bounded Fubini integrals for each row. In particular the mark in the birth term uses the **right** endpoint. Combining gives
$$
\sqrt N\{T^N_{k_h}(f)-\pi f\}
=X_0(G_0)+N^{-1/2}\sum_{i<k_h}\xi_{i+1}(G_{(i+1)/N})+o_{L^2}(1). \tag{6}
$$

To match [`SectionResponse`](../../ParticleSectionLimit.lean), take $J_N=k_h$. The left side of (6) differs from the initial and discounted innovation projection of $f$ plus `discountDeviation` by $o_{\Pr}(1)$. Indeed `total_discount` bounds the width correction on every stream, and [`discount_residual_uniform`](../../ParticleSectionResidual.lean) replaces the prediction drift by the centred difference at the **actual** cut. Equivalently one may first use (3) on the rounded grid in (5), then return to that actual-cut expression by the same comparison. The right side of (6) without its remainder is the projection of $G$ at the right endpoints. Subtracting gives precisely the asserted response approximation on the direct noise, after division by a common positive bound if needed.

### From pointwise errors to the Lean limit

At $i=\lfloor Ns\rfloor$ write $t=\min((i+1)/N,h)$. [The local error](../../ParticleSectionResponseData.lean) in record units is
$$
R_i(B_s)-F_i(B_s)-N\left[w_{i+1}(p_i(f)-m_i(f))+p_i(P_t)-I_i^N P_t\right].
$$
The [pathwise bound](../../ParticleSectionResponseBound.lean) charges three changes of centred mask, the mesh budget, a quadratic cut error and the bounded cost of moving to the right endpoint. Call the displayed local error $e_s$. For a unit mark $|e_s|\le CN$ with $C=2(1+h)K+4$ on [every stream](../../ParticleSectionResponseIntegral.lean). Taking excess $2\log N$ for the root and mesh bounds gives [failure probability](../../ParticleSectionResponseTail.lean) at most $18/N^2$ for $|e_s|\ge\delta\sqrt N$ at every fixed $\delta>0$, eventually with one population threshold for all deterministic $s\in[0,h]$. The event may depend on $s$. By [Cauchy–Schwarz in time and Fubini](../../ParticleSectionMeanSquareAverage.lean),
$$
\mathbb E\left(\int_0^h |e_s|\,ds\right)^2
\le h\int_0^h \mathbb E e_s^2\,ds
\le h^2(\delta^2 N+18 C^2).
$$
This uses joint measurability of the record and the step function. There is no union over time.

[The finite exchange](../../ParticleSectionExchange.lean) and [last partial cell](../../ParticleSectionCellSum.lean) leave at most $4/\sqrt N$. The exact-width remainder adds at most $2/\sqrt N$. Bound the [squared error in (6)](../../ParticleSectionMeanSquareBound.lean) by $[2(\int_0^h |e_s|\,ds)^2+72]/N$. Send $N$ to infinity and then $\delta$ to zero. [The resulting limit](../../ParticleSectionMeanSquareLimit.lean) and [restoration of the original scale](../../ParticleSectionMeanSquareLaw.lean) give `S.total_projection_L2` with integrability for every row. This argument combines the prediction drift and the backward exchange directly. It needs no mean-square estimate for the separate discount residual.

## 5. The Gaussian law and actual moments

The [direct array theorem](../../ParticleSectionDriving.lean) applies to the right side of (6). Extend $G$ by constants outside $[0,h]$ to preserve its global supremum bound and Lipschitz constant. Divide both the initial and event marks by a common positive bound at least one and multiply the resulting Gaussian limit back by that constant. The theorem requires convergence of the deterministic variance sum
$$
\frac1N\sum_{i<k_h}\big[I_i^N(G_{(i+1)/N}^2)-(I_i^N G_{(i+1)/N})^2\big].
$$
[Right-endpoint quadrature](../../ParticleSectionCurve.lean) gives convergence to the integral in $V_h(f,f)$. The clock radii differ from $e^{-(i+1)/N}$ by $O_H(1/N)$ uniformly, are bounded away from zero, and the prior mass of a strip is its width. The Lipschitz property of $G$ gives continuity of the integrand. The [bracket comparison](../../ParticleSectionBracket.lean) is uniform in deterministic row and event marks, so this Riemann calculation also identifies the predictable variance in mean. [Initial factorisation](../../ParticleSectionInitial.lean) adds the initial covariance without assuming independence of the initial cloud and later births. This proves the claimed marginal law, including $h=0$, where it reduces to the ordinary initial empirical CLT.

For random indices restrict first to $J_N\le\lfloor NH\rfloor$ for some $H>h$, replacing later values by the cap. Consistency makes the probability of a change vanish. For the weighted martingale sum the difference from its value at $k_h$ vanishes in probability by [the short-window estimate](../../ParticleSectionWindow.lean), using the deterministic array $w_{i+1}f$. For the drift, within $|J_N/N-h|\le\epsilon$ the absolute difference is bounded by $1/N$ times the sum of the absolute scaled drifts in the deterministic window $|i/N-h|\le\epsilon+2/N$. Its expectation is $O_H(\epsilon+1/N)$ by the [per-time bounds](../../ParticleSectionLiveBound.lean) in section 1. [The drift window](../../ParticleSectionDriftWindow.lean) and [total window](../../ParticleSectionReduction.lean) formalise this step. Let $\epsilon$ decrease to zero after the population limit. This argument allows a non-adapted choice of $J_N$.

To obtain moments on the capped horizon, the initial error has moments of all fixed orders uniformly by the root estimate. For the drift the [live error tail](../../ParticleSectionLiveBound.lean) is exponential at each deterministic time. Integrating it gives uniform bounds of every finite order. The [Lean estimate](../../ParticleSectionMeanSquareLive.lean) covers each positive integer order at a fixed time. Use Minkowski's inequality and the sum of the per-time $L^p$ bounds for $\sqrt N(p_i-m_i)$ divided by $N$. For the weighted martingale maximum, its increments are conditionally centred and bounded by $2\|f\|_\infty/\sqrt N$. Convexity of the exponential on the interval between these bounds gives the conditional exponential bound $\cosh(2\lambda\|f\|_\infty/\sqrt N)\le e^{2\lambda^2\|f\|_\infty^2/N}$. Stopping the exponential at either signed crossing and optimising gives a Gaussian upper tail $2\exp(-x^2/(8H\|f\|_\infty^2))$ for the absolute maximum, with zero increments handled directly. This proves uniform integrability of every fixed power. If the chance of exceeding the cap is smaller than any inverse power, the deterministic bound $2\sqrt N\|f\|_\infty$ controls the original scaled total there. Thus all moments transfer. The preceding argument also gives (6) with $J_N$ on the left in every finite $L^p$ under this tail assumption, by interpolation. Apply it to linear combinations for joint moments. The [Lean argument below](#higher-moments-on-the-labelled-rows) obtains all fixed moments using an exponential tail and a direct product estimate.

For the two searches, the index hypotheses follow from [the stopped consistency theorem](../../ParticleSectionEndpoint.lean). For deadlines eventually at least $c>h$, take a fixed horizon strictly between $h$ and $c$. The finite and uncapped searches agree whenever a hit occurs through that horizon. On $T^N_J(L)>\pi L/2$ the centred posterior equals $T^N_J(c)\,\pi L/T^N_J(L)$ with $c=L(u-b)/\pi L$. The excluded event has probability smaller than any inverse power by the [fixed-accuracy report bound](../../ParticleSectionReports.lean). The posterior is bounded by $\|u\|_\infty$, including its zero-denominator fallback. Slutsky's theorem and the same uniform integrability argument prove the ratio assertion.

[The Lean ratio theorem](../../ParticleSectionRatio.lean) transfers a marginal weak limit at any common measurable index with a consistent denominator of positive limiting mean. It uses `sectionContrast` equal to $L(u-b)$, so the limiting variance is that of the unnormalised contrast divided by $(\pi L)^2$. For this transfer alone the weight may have either sign. The [two-search version](../../ParticleSectionPosterior.lean) also permits prior scaling of this contrast by a positive bound. The proof of actual posterior moments uses nonnegative $L$. The upper-tail condition at the searches follows from the fixed-error bounds for the index.

### Joint convergence and second moments in Lean

For a finite list $f_1,\ldots,f_p$ and coefficients $a_i$, [uniqueness of the backward solution](../../ParticleSectionJointCurve.lean) gives $G^{\sum_i a_i f_i}_s=\sum_i a_iG^{f_i}_s$. At each time integrate under the strict prior of mass one after normalisation. [Expanding the variance](../../ParticleSectionJointVariance.lean) and interchanging finite sums with the time integral yields
$$
V_h\left(\sum_i a_i f_i,\sum_i a_i f_i\right)=\sum_{i,j}a_i a_j V_h(f_i,f_j).
$$
This proves [positive semidefiniteness](../../ParticleSectionJointMatrix.lean). The completed total has [the same linearity on every stream](../../ParticleSectionJointSum.lean) at a common index. The scalar CLT thus gives the [full vector limit](../../ParticleSectionJointTotal.lean) by Cramér–Wold, even for duplicate coordinates. Replace a posterior by the scaled total of its normalised contrast. The [error vanishes in probability](../../ParticleSectionJointRatio.lean), so a [finite union](../../ParticleSectionJointLift.lean) gives the joint law of the observed vector.

At $\lfloor Nh\rfloor$ the [initial sample](../../ParticleSectionMeanSquareInitial.lean) has exactly the stated variance after scaling. Conditional centring makes each birth innovation orthogonal to the preceding projection including the initial sample. The [mean bracket estimate and quadrature](../../ParticleSectionMeanSquareProjection.lean) therefore identify the second moment of the projection. [Mean-square convergence](../../ParticleSectionMeanSquareLaw.lean) gives the actual scaled bias and variance of the completed total.

For first and second moments of random-index reports the Lean proof uses the sufficient condition
$$
N\Pr(|J_N/N-h|\ge\epsilon)\to0\qquad(\epsilon>0).
$$
[Both searches satisfy it](../../ParticleSectionMeanSquareIndex.lean). Inside the window of radius $\epsilon\le1$, the [martingale maximum and sum of absolute drifts](../../ParticleSectionMeanSquareWindow.lean) have a common majorant for the two endpoint differences with second moment at most $(384+18C')\epsilon$, where $C'$ bounds the second moment of the scaled per-event drift. The two width errors cost at most $4/\sqrt N$. Outside the window the difference of two unit-mark reports is at most $2\sqrt N$. Thus [changing the index costs $o_{L^2}(1)$](../../ParticleSectionMeanSquareRandom.lean). The condition concerns deviations at each fixed accuracy. No rate for the width of a shrinking window is used.

Write $d=\pi L>0$ and fix $0<\epsilon\le1$. On $|T^N_J(L)-d|<\epsilon d/2$ the ratio error relative to the normalised contrast has multiplier bounded by $\epsilon$, since $|d/T^N_J(L)-1|\le\epsilon$. The contrast has bounded second moment after scaling. On the exceptional event, of probability $o(1/N)$, both scaled reports are bounded by a constant times $\sqrt N$ by nonnegativity of $L$, including the zero fallback. [This proves the ratio comparison in mean square](../../ParticleSectionMeanSquareRatio.lean). Apply the comparison to two coordinates and their sum. [Polarisation](../../ParticleSectionMeanSquarePair.lean) and [undoing the centring and scaling](../../ParticleSectionMeanSquareRaw.lean) give the actual $N$-scaled covariance of any two reports.

### Higher moments on the labelled rows

Here is the argument used in Lean. It needs only a fixed exponential tilt. For a deterministic unit mark, let $Y_i$ denote the centred birth innovation with weight $w_{i+1}$, conditional on the history before the fresh order. Then $|Y_i|\le2$ and $Y_i$ is measurable after event $i+1$. For $a=\pm1/(4\sqrt N)$ we have $|aY_i|\le1/2$ and $(aY_i)^2\le1/N$. Thus
$$
\exp(aY_i-1/N)\le 1+aY_i.
$$
The conditional expectation is at most one. Apply the [prefix bound](../../ParticleSectionHigherMax.lean) to the product for each sign. With $M=\max_{0\le j\le\lfloor NT\rfloor}|\sum_{i<j}Y_i|/\sqrt N$, this gives
$$
\Pr(M>4(T+\log 2+u))\le e^{-u},\qquad
\|M\|_p\le4(T+\log 2+p)
$$
for $u>0$ and positive integer $p$. The [initial empirical fluctuation](../../ParticleSectionHigherProjection.lean) has norm at most $1+\log 2+p$ by the source tail at zero. If $A$ bounds the $p$-norm of each scaled prediction minus live mean, the [absolute drift sum](../../ParticleSectionHigherDrift.lean) costs at most $\lfloor NT\rfloor A/N$. The [exact-width identity](../../ParticleSectionDiscount.lean) adds at most $2/\sqrt N$. The resulting [majorant](../../ParticleSectionHigherTotal.lean) covers all completed indices through the cap simultaneously. Its norm bound precedes the choice of row and deterministic unit mark.

For a [capped index](../../ParticleSectionHigherIndex.lean) require some $T\ge0$ with $N^a\Pr(J_N>\lfloor NT\rfloor)\to0$ for every natural $a$. Off the cap the absolute scaled total is bounded by $2\sqrt N\|f\|_\infty$. The cap gives uniform moment bounds even for an inconsistent index. Consistency is used separately to identify the limit. This condition on one upper tail and the earlier $o(1/N)$ condition at every fixed accuracy play different roles.

Write $d=\pi L>0$, $b=\pi(Lu)/d$, $c=L(u-b)/d$ and $Z_J(g)=\sqrt N(T^N_J(g)-\pi g)$. Let $R_J$ be the centred, scaled posterior. The [pointwise estimate](../../ParticleSectionHigherRatio.lean)
$$
|R_J|\le 2|Z_J(c)|+\frac{2(\|u\|_\infty+|b|)}{d}|Z_J(L)|
$$
holds on every stream. Here the norms are pointwise bounds. If $|T^N_J(L)-d|<d/2$, the first term suffices by the ratio identity. Otherwise $|Z_J(L)|\ge \sqrt N\,d/2$ and the second term suffices by the posterior bound, including the zero fallback. This argument avoids a separate tail estimate for the denominator.

Let $E_N$ be the difference of one scaled report at $J_N$ and the deterministic projection in (6) for its effective mark. It [converges to zero in probability](../../ParticleSectionHigherProbability.lean) on the same row. The projection uses the initial cloud and a deterministic array of uniformly bounded event marks. The same maximal bound controls it. For any real $r>0$ take an integer $p>2r$. Now $|E_N|^{2r}\le1+|E_N|^p$ gives [uniform integrability](../../ParticleSectionHigherLimit.lean) of $|E_N|^r$ and hence [convergence of its expectation to zero](../../ParticleSectionHigherError.lean). This also covers $0<r<1$.

For a product of $k>0$ coordinates $Z_{j(a)}$, its square is bounded by $(\sum_i |Z_i|)^{2k}$. Minkowski and the coordinate bounds control the expectation uniformly in the row. Apply the joint weak limit to the continuous product map and use this [square bound](../../ParticleSectionHigherMixed.lean) to pass to expectations. [The result](../../ParticleSectionHigherLaw.lean) allows repetitions, the empty product and degenerate covariance matrices. All coordinates use the same index. It makes no assertion of convergence of moments of the stopping index itself.

## 6. Growing pools and checks

For a joint disintegration implemented by `Shared.Draws` suppose that for every real $A$ we eventually have
$$
m_N+1\ge N^{d+1}\exp(A\sqrt{\log N}).
$$
For $d=0$, [agreement through a hit](../../ParticleSectionTransfer.lean) controls every measurable event of the stopped vector by a common $o(1)$ error. The [closed-set criterion](../../ParticleSectionJointWeak.lean) transfers the [joint Gaussian law](../../ParticleSectionJointPool.lean) for either search. For $d=1$ the event error is $o(1/N)$. [Integrating shifted tails](../../ParticleSectionMeanSquareCompare.lean) gives the same rate for differences of expectations of bounded statistics. Apply this to two unscaled reports and their product to transfer [scaled bias and covariance](../../ParticleSectionMeanSquarePool.lean). The finite deadline reads only the prefix through the first hit on agreement. This comparison does not cover arbitrary later indices.

### The degree of a product determines a sufficient pool rate

For any natural $d$, [`tracks_order`](../../ParticleSectionHigherTracks.lean) uses the same coupling through $\lfloor N(h+1)\rfloor$. The missed-hit probability for the exact sampler is smaller than every inverse power. The [explicit rate](../../ParticleSharedSlow.lean) bounds the probability of prefix disagreement by $o(N^{-d})$. It suffices to take the single constant $A=2(d+3+2(h+1))$ in the displayed growth condition. The two errors together bound the discrepancy for every measurable event determined through the strict hit. This includes a shorter deadline on a row where it precedes that hit.

A [product of $k\le2d$ scaled coordinates](../../ParticleSectionHigherProduct.lean) is bounded on every history by $C N^{k/2}\le C N^d$. If $e_N$ is the common event bound, [tail integration](../../ParticleSectionHigherCompare.lean) bounds the difference of product expectations by $2CN^de_N\to0$. Hence [both searches](../../ParticleSectionHigherPool.lean) have the exact sampler's mixed moments through degree $2d$ in the limit. The [choice](../../ParticleSectionHigherSize.lean) $m_N=\lfloor N^{d+1}\exp((\log N)^{3/4})\rfloor$ works for each fixed $d$. A single sequence eventually dominating every population power works for all fixed degrees. These sufficient rates do not establish a minimum pool size. For odd $k$ the integer choice $d=\lceil k/2\rceil$ loses half a power against the product bound $CN^{k/2}$.

For example, to transfer a product of two squared coordinates take $d=2$. The weaker event rate for second moments alone cannot justify this transfer. Compare a zero random variable with a raw report equal to one with probability $N^{-2}$ and zero otherwise, both scaled about zero by $\sqrt N$. The event discrepancy is $N^{-2}=o(1/N)$ but their fourth moments differ by one. This [two-point check](check_section_gaussian.py) concerns the information in an event bound. It gives no lower bound for a specific sampler.

If $K_a f(x)=f(x)$ for every real $a$ and every $x$ with $z(x)\le a$, then $D_s f=0$ and $P_s=0$. Thus $V_h(f,f)$ [reduces](../../ParticleSectionResponseChecks.lean) to the initial variance plus the discounted integral of the innovation variance. For $f=1$ both variances are zero, as required by the exact volume identity. For a general mark $P$ need not vanish. The [discounted drift](../../ParticleSectionDiscount.lean) cannot simply be dropped. The argument makes no Gaussian assertion for the stopping time itself or for an arbitrary live mark at a discontinuous shell.

### A check where the correction changes the answer

Let the prior be a uniform rank times an independent fair sign $f=\pm1$, and put $q=e^{-h}$. Consider two implementations of exactly the same rank law.

* If the auxiliary retains the sign, $K_a f=f$ on eligible seeds. The response vanishes. The finite-row prediction can still differ from the live mean because the deleted label is excluded. [Its accumulated contribution](../../ParticleSectionInvariant.lean) vanishes at the fluctuation scale. The initial variance is one and the innovation variance integrates to $(1-q^2)/2$. Thus $V_h=(3-q^2)/2$.
* With one full-prior section, every birth refreshes the sign. The conditional mean of $f$ times any rank function is zero on each positive strict section. Its shell integral is also zero. Hence $A_s P_s=0$ for
  $$P_s=-f\int_s^h e^{-u}1_{\{z<e^{-u}\}}\,du.$$
  On $z<e^{-s}$, $G_s=f\max(z,q)$. In particular $G_0$ has this form almost surely. At radius $r\ge q$, the mean square under the strict prior is $(r^2+2q^3/r)/3$. Adding the initial value at $r=1$ to the integral over $s$ gives
  $$V_h=\frac{1+2q^3}{3}+\frac{1-q^2}{6}+\frac{2(q^2-q^3)}{3}
        =\frac{1+q^2}{2}.$$

There is a second way to obtain the latter value. Conditional on all rank choices at a deterministic horizon, the deleted and remaining labels have independent signs. The scaled variance is $N\sum_{i<\lfloor Nh\rfloor}(w_i-w_{i+1})^2+w_{\lfloor Nh\rfloor}^2$. The geometric sum tends to $(1-q^2)/2$ and the live contribution tends to $q^2$. At $h=\log 2$ the two variances are $11/8$ and $5/8$. Omitting the response would assign $11/8$ to both. [Exact arithmetic checks](check_section_gaussian.py)

### A negative cross-covariance

Take two independent fair signs $R,F$, independent of rank. Retain $R$ and refresh $F$ on each redraw. At current radius $r=e^{-s}$, the backward curve of $aR+bF$ on the strict prior equals $arR+b\max(z,q)F$. The two components have zero cross term. At $h=\log 2$ take the total of $R+2F$ and the posterior of $F-R$ under $L=1$. Their covariance matrix is
$$
\begin{pmatrix}1&2\\-1&1\end{pmatrix}
\begin{pmatrix}11/8&0\\0&5/8\end{pmatrix}
\begin{pmatrix}1&-1\\2&1\end{pmatrix}
=\begin{pmatrix}31/8&-1/8\\-1/8&2\end{pmatrix}.
$$
[The rational checks](check_section_gaussian.py) integrate the rank pieces separately, including dependent and zero coordinates, and test the quadratic identity for signed coefficients. The same script checks the posterior error bound and zero fallback.

### A fourth moment at time zero

At $h=0$ take independent fair signs $S,T$ and marks $X=2S+T$, $Y=S-3T$. The covariance entries are $5,10,-1$ for the two variances and the cross-covariance respectively. For their scaled empirical means $U_N,V_N$, the Gaussian pairing sum is $5\cdot10+2(-1)^2=52$. The contribution where all four labels coincide uses $\mathbb E[X^2Y^2]=26$. Therefore
$$
\mathbb E[U_N^2V_N^2]=(1-1/N)52+26/N=52-26/N.
$$
[Direct enumeration](check_section_gaussian.py) checks this identity and the other mixed products through degree six against the independent sign expansion for $2\le N\le20$.
