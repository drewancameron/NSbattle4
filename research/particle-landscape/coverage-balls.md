# Coverage balls on a dependent live cloud

29 December 2026 · [Proof review and programme](extension-review.md) · [Historical record identity](../../ParticleRawLiveBound.lean)

**Status.** This note gives analytical arguments for new targets. They have not been formalised in Lean. The bounds apply to specified one-death algorithms. They give no guarantee for the radius chosen by a particular implementation.

## Which distribution does the algorithm sample?

Write $A_a=\{z<a\}$, $\pi(A_a)=a$, $\mu_a=\pi(\cdot\mid A_a)$. Here $a$ is a mass, not a time. Let $U$ be a union of balls or ellipsoids built after deleting a worst label, frozen for the birth.

* **Direct draws.** Draw from $\pi(\cdot\mid U)$ until the point is in $A_a$. If the intersection has positive mass, the output law is $\pi(\cdot\mid U\cap A_a)$. Its total variation distance (supremum over events) from $\mu_a$ is exactly $\pi(A_a\setminus U)/a$. Exterior volume costs evaluations. Holes change the distribution. In a uniform prior cube, drawing a ball in proportion to its full volume, drawing uniformly inside, rejecting outside the cube and retaining with probability $1/m(y)$ for overlap count $m(y)$ gives the correct union proposal by cancellation. Carry out the corresponding density correction for nonuniform priors.
* **An independence Metropolis proposal.** For example take $Q_U=\epsilon\pi+(1-\epsilon)\sum_i w_i Q_i$ with $0<\epsilon<1$, where $Q_i$ is a ball distribution and $q_U=dQ_U/d\pi$ is evaluable. For a seed in the strict cut accept $y$ exactly with probability $1_{A_a}(y)\min(1,q_U(x)/q_U(y))$. Overlap is already in $q_U$. The stationary accepted flux is symmetric, proportional to $1_{A_a}(x)1_{A_a}(y)\min(q_U(x),q_U(y))\pi(dx)\pi(dy)$. In fact the kernel dominates $\epsilon a\mu_a$ on the interior. Use the same formula at a tied boundary seed, retaining the seed on failure. This is a valid specified boundary convention even though equilibrium places no mass there. Full support helps movement. The balance calculation by itself would also allow reducible proposals.
* **A screened attempt.** Propose using a fixed prior-reversible kernel $R$ and stay put whenever the destination fails the cut or falls outside $U$. This can save expensive evaluations. If all surviving seeds are in $U$, it is equivalent on the realised seeds to checking both endpoints for membership of $U$. It differs from resampling until success. A quantitative comparison with the original fixed schedule appears below.

For the Metropolis version every *frozen* proposal preserves $\mu_a$. The empirical law of the seed need not be $\mu_a$ conditionally on the fitted proposal. One still needs a fluctuation estimate for that fitted kernel. No small-hole hypothesis alone controls its transition probabilities.

[Buchner's MLFriends analysis, §§2–3](https://arxiv.org/pdf/2606.22930) treats bootstrap radii using a homogeneous independent point model and gives heuristic coverage bounds. The coverage argument uses independence only at initialization. The comparison for direct draws also uses the known law of a separate ideal reference. The rates below give sufficient conditions and can be conservative.

## 1. An initial sample certificate valid at every event

Assume $N$ iid initial states, uniform prior ranks, one worst-rank death per event, unchanged surviving positions and a newborn with rank at most the deleted rank. A fresh uniform order resolves ties. At event $k+1$ write $a_k$ for the pre-deletion maximum and $U_k$ for the proposal region. **Every initial label with rank strictly below $a_k$ is still a survivor.** All earlier deleted ranks were at least $a_k$. This argument survives exact copies, failed moves and arbitrary adaptation.

Take a deterministic measurable partition into $m$ cells. Suppose $U_k$ includes every cell containing a surviving label. It suffices that the cells have diameter at most the guaranteed ball radius, with a fixed metric and closed balls. For an adaptive metric, require each fitted ball to contain such a fixed-metric ball. Cells may instead be formed in a lower-dimensional parameterisation.

For each cell $D$ let $b_D$ be the minimum initial rank in $D$, or $1$ if empty. Put
$$
W_D=\pi(D\cap A_{b_D}),\qquad B_N=\sum_D W_D.
$$
If $a_k>b_D$ then the whole cell is covered. If $a_k\le b_D$ its contribution to uncovered mass is at most $W_D$. Thus on every run
$$
\sup_{k\ge0}\pi(A_{a_k}\setminus U_k)\le B_N.
$$
For $0<u<\pi(D)$ choose a deterministic rank $b$ with $\pi(D\cap A_b)=u$, possible by continuity. If $W_D>u$ no initial point was in that set. Hence $\Pr(W_D>u)\le(1-u)^N$. Integrating and using the triangle inequality gives
$$
\mathbb E B_N\le \frac{m}{N+1},\qquad
\|B_N\|_p\le (p!)^{1/p}\frac{m}{N}\quad(p=1,2,\dots).
$$
There is no union bound over the $O(N)$ events. The result also works on an augmented space with randomized ranks, using cells lifted from the geometric coordinates. On a noncompact space one can leave a deterministic tail outside the partition and add its prior mass to $B_N$.

For a unit cube in fixed dimension $d$, a regular partition has $m=O_d(h^{-d})$ for radius floor $h$. The condition $m=o(\sqrt N)$ therefore follows from $\sqrt N h^d\to\infty$. This floor can be expensive in high dimension. Smaller practical radii may succeed on particular problems.

### A smaller floor with regular geometry

Suppose for all $a\ge a_0>0$ and $x\in A_a$ one has $\pi(A_a\cap B(x,h/2))\ge c h^d$. Use a deterministic $h/2$-net of the support of size at most $C h^{-d}$. For each net centre $y$, the sets $A_a\cap B(y,h)$ are nested. Searching within $h$ of each net centre gives coverage by **balls of radius $3h/2$** about the survivors. Indeed, if $y$ is within $h/2$ of $x$, its search ball contains $B(x,h/2)$. The first deterministic slice in that ball of mass $c h^d$ contains an initial draw except with probability at most $e^{-cNh^d}$. Skip centres for which that mass is unattainable. A union bound gives failure probability at most $Ch^{-d}e^{-cNh^d}$ simultaneously for all these cuts. Thus a sufficiently large constant times $(\log N/N)^{1/d}$ suffices for full coverage under this thickness assumption. Thin islands and newly appearing components deserve separate checks. The argument below allows holes.

## 2. Why small uncovered mass can suffice for a path CLT

Here is a finite-horizon perturbation argument for bounded observables. It avoids demanding agreement at every birth, which would typically require much smaller errors. Compare two systems with the same iid starting cloud and the rank and deletion conventions above. Let $D_k$ be the number of unmatched labels on either side after optimally matching equal states with multiplicity. Write $a_k,b_k$ for the two pre-deletion maxima. Use $M_k$ for the number of unequal paired births through event $k$.

**Hypothesis on the two conditional birth laws.** After coupling the deletions as below, assume their total variation distance is bounded by
$$
C_H\left(B_N+|a_k-b_k|+D_k/N\right).
\tag{1}
$$
Use a common nonnegative initial-sample bound $B_N$ as above. The estimate may hold only until the reference cut falls below $c_H>0$, if that reference event has vanishing probability by $\lfloor NH\rfloor$. In this case stop the comparison at that event. All moment estimates below refer to the stopped comparison unless the exceptional probability is also controlled. Assume measurable draws and couplings on standard Borel spaces.

**Deletion.** Give each pair of matched labels a common continuous random priority and the other labels independent priorities, freshly each event. Each marginal gets a uniform order. If both deletions remove matched labels they remove the same pair, since the highest rank and winning priority among common labels are shared. When at least one deletion is unmatched, counting the remaining shared pairs shows that at most $D_k$ slots per side are unmatched among the survivors. A maximal coupling of the births therefore gives $D_k\le M_k$ by induction. Ties require no small-shell estimate in this step.

**Cutoff.** If $a_k<b_k$, every initial label in $(a_k,b_k)$ survives in the second cloud and cannot be in the first. At most $D_k$ initial ranks lie in this interval. The reverse inequality is identical with labels exchanged. For iid uniform ranks there is an initial-sample random variable $J_N$ with $\|J_N\|_p\le C_p\log(eN)$ for every fixed positive integer $p$ such that every open interval $I\subset[0,1]$ satisfies
$$
 N|I|\le 2\#\{i:z(X_i)\in I\}+J_N.
$$
To see this, take the positive part of the largest deficit $N|I|-2\#\{i:z(X_i)\in I\}$ over intervals on the $1/N$ grid and add two for rounding inwards. A deficit exceeding $v$ requires grid mean greater than $v$ and count below half its mean. A binomial lower-tail bound and a union bound give probability at most $(N+1)^2e^{-v/8}$ before rounding. Consequently $N|a_k-b_k|\le 2M_k+J_N$ for all $k$.

**Propagation.** Set $S_k=1+J_N+NB_N+M_k$. By (1) the conditional probability that $M_k$ increases by one is at most $C'_H S_k/N$. Since $(s+1)^p-s^p\le p2^{p-1}s^{p-1}$ for $s\ge1$,
$$
\mathbb E[S_{k+1}^p\mid\mathcal F_k]\le(1+C_{p,H}/N)S_k^p.
$$
Iteration through $\lfloor NH\rfloor$ gives $\|M_{\lfloor NH\rfloor}\|_p\le C'_{p,H}(1+\log(eN)+N\|B_N\|_p)$. Thus $m=o(\sqrt N)$ suffices for $M_{\lfloor NH\rfloor}=o_{\Pr}(\sqrt N)$. The estimate also works for any initial bound with $\sqrt N\|B_N\|_p\to0$.

**Reports.** For $|f|\le1$ the normalized historical records and live means differ by at most $2M_k/N$ each. The same holds for deterministic moving-cut marks. Cumulative deleted sums divided by $N$ differ by at most $4M_k/N$ since deletions are the historical record minus the live cloud. Summation by parts with decreasing widths $e^{-(j-1)/N}-e^{-j/N}\le 1/N$ bounds the difference in weighted dead sums by $4M_k/N$. Adding the live remainder gives $6M_k/N$ for completed totals. These uniform bounds transfer fixed-horizon root-$N$ weak limits, including vector paths. A fractional final record costs at most $2/N$ extra. With (1) on the full horizon they also transfer fixed-order moments of the scaled differences. Masses use the cutoff bound above. Log clocks need localization away from zero for weak convergence and additional tail control for moments. Stopped totals need a consistent crossing, tight fluctuations with continuous limit and a constant total centre. This comparison alone says nothing about a genealogy-based variance fit.

### Two applications of (1)

1. **Direct ball sampling against ideal refresh.** The reference birth is an independent $\pi(\cdot\mid A_{b_k})$ draw. The alternative draws from $\pi(\cdot\mid U_k\cap A_{a_k})$ with some specified rank-respecting fallback on an empty intersection. For any sets $D,E$ of positive mass the conditional laws differ in total variation by $1-\pi(D\cap E)/\max(\pi(D),\pi(E))$. This gives (1) with numerator at most $B_N+|a_k-b_k|$ and denominator at least $b_k$. If the alternative set is null, that numerator is at least $b_k$ and the bound is still valid. Existence of a fallback as a mathematical rule does not supply an algorithm for detecting empty intersections. On the good event $B_N<a_k$ ordinary rejection terminates almost surely. For the ideal reference the successive negative log shrinkages are iid exponentials of rate $N$ by conditioning on the maximum of uniform ranks. Thus the chance that $b_{\lfloor NH\rfloor}<e^{-H-1}$ decays exponentially for fixed $H$. This comparison transfers **the ideal reference law for the same statistic**. An independent constrained draw differs from a single attempted prior redraw. The latter is a fixed-schedule move in this repository.
2. **Ball-screened MCMC against a proved fixed schedule.** Suppose each of a fixed number $T$ of prior-reversible factors satisfies $R_i(x,dy)\le C\pi(dy)$ off the diagonal, uniformly in $x$. Couple the uniform seed draws by matched survivor labels. The chance of different seeds is at most $D_k/(N-1)$. While states coincide use the same proposal. A difference then requires a destination in the strip between cutoffs or in $A_{a_k}\setminus U_k$. Diagonal proposals cannot separate the states. A union bound gives (1) with $D_k/(N-1)+TC(|a_k-b_k|+B_N)$ as the bound, globally. The reference is covered by the [uniform-rank theorem](../../ParticleRandomRankCLT.lean) and the [completed-total path law](../../ParticleConullPathTotal.lean). On a uniform cube a fixed bounded-density symmetric random walk with rejection outside the cube satisfies this domination. The screened run consequently inherits the reference's bounded completed-total CLT on every fixed horizon under the stated floor. This conclusion does not require the screened algorithm itself to be a fixed schedule.

## 3. What remains for practical radii

A useful experiment would fix a uniform cube with two separated components and log the union's missed constrained mass, exterior mass, proposal multiplicity and cost at each event. Compare a fixed floor, a bootstrap radius alone, and their maximum. For the Metropolis version also vary the defensive fraction $\epsilon$. A region that covers every point may still generate many self-transitions. A small missed component can be inconsequential for evidence while destroying a targeted conditional estimate. The open mathematical question is whether the actual random radii, evolving metric, retained centres and update frequency give a sufficiently small accumulated prediction error on their own dependent rows. None of the fixed-horizon bounds above is uniform as $H$ grows.
