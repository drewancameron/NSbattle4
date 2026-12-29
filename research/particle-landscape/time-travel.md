# Positive mesh time moments under the original model assumptions

**Proved in Lean · 28 December 2026.** For the original Gaussian sampler the [law and the first two moments](../../ParticleTimeModelEndpoint.lean) now follow together from `Model` and a positive limiting mesh ratio. The key [travel estimate](../../ParticleTimeTravelBound.lean) follows by tracking a surviving family through nested convex likelihood cuts. The proof allows the likelihood potential and the prior density to vary independently within the model assumptions.

## Statement

Use [`Model` and the original row](../../Challenge.lean). Let $N=n+2$, $\delta_N>0$, $N\delta_N\to\rho>0$ and let $K$ be the first strict uncapped hit after replacement. Write
$$
 R_0=\max_i\|X_i(0)\|,\qquad \tau_N=K/N,\qquad
 p=\min(1/2,2b/d),\qquad X_N=N^p(t_N-\tau_N),
$$
where $t_N>0$ is the exact fluid crossing solving `remainderCentre M (t n) = δ n * deadCentre M (t n)`.

**Travel bound.** There is a constant $D>0$ such that eventually
$$
 \Pr\{K>e^{DN}(1+R_0)\}\le e^{-N^2}.
 \tag{1}
$$

**Moment conclusion.** For the weak limit $Y$ of $X_N$,
$$
 N^p(t_N-\mathbb E\tau_N)\to\mathbb E Y,\qquad
 N^{2p}\,\mathbb E(t_N-\tau_N)^2\to\mathbb E Y^2,\qquad
 N^{2p}\operatorname{Var}(\tau_N)\to\operatorname{Var}(Y).
$$
For $d<4b$, $Y$ is centered normal of variance $V_\infty/Z^2$. For $d\ge4b$ use the [mesh endpoint law](endpoint-plan.md) with the independent Gaussian term at $d=4b$. See the [bias and variance formulas](time-moments.md#at-the-population-mesh). No extra tail, growth, symmetry or alignment assumption on the prior or likelihood is used.

**Why (1) suffices.** The [radius criterion](time-energy.md#the-radius-criterion-for-arbitrary-priors) leaves only the second moment on a subset of
$$
 \{\tau_N>t_N+2,\ e^{DN}(1+R_0)<|X_N|
       \le\exp(T\log 2\,N\log N+CN)\}.
$$
On this event $\tau_N>t_N>0$, so $|X_N|=N^p(\tau_N-t_N)\le N\tau_N=K$. The squared upper bound times $e^{-N^2}$ tends to zero for each fixed $C$. In the criterion one may fix the radius exponent to $D$ for every pair of window constants. This uses the finite prior spatial second moment through [the bound on the removed part](../../ParticleTimeEnergyRadius.lean).

**Lean interface.** Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use [`mesh_time_endpoint_model M hδ hr hρ`](../../ParticleTimeModelEndpoint.lean) to get the minimizer, a common exact crossing, the weak law and `TimeMoments`. Given a crossing, use [`mesh_time_moments_model M hx hδ hr hρ ht hdim`](../../ParticleTimeModel.lean) for $d\ge4b$ or `mesh_time_gaussian_moments_model M hδ hr hρ ht hlt` for $d<4b$. The explicit formulas are `mesh_time_bias_variance_model` and `mesh_time_gaussian_bias_variance_model`. The proof of (1) is [`mesh_travel_bound M hδ hr hρ`](../../ParticleTimeTravelBound.lean). [Public examples](CheckExtensions.lean#L160)

## An eventual lower bound on the mesh ratio

Suppose $\delta_N>0$ tends to zero and $N\delta_N\ge\rho_0>0$ eventually. Allow the ratio to oscillate or grow. For $0<a\le\min(1/2,2b/d)$ put $W_N=N^a(t_N-\tau_N)$. For each $\epsilon>0$, there is a finite $D_\epsilon>0$ such that on **every row**, for every event $E$ measurable on the whole run,
$$
 \mathbb E[W_N^2\mathbf 1_E]\le \epsilon + D_\epsilon\Pr(E).
$$
Taking the whole space bounds the second moments uniformly. Taking $E=\{|W_N|>r\}$ and applying Markov's inequality gives uniform integrability of the squares. The contribution from any sequence of events of vanishing probability goes to zero. In particular this settles the delay beyond $t_N+2$ in every dimension, without needing a limit law. See [`above_time_uniform_model`, `above_time_rare_model` and `above_time_delay_model`](../../ParticleTimeModelEvents.lean).

To see why, couple the two tolerances on the same row. The actual hit at $\delta_N$ occurs no later than at $\rho_0/N$. This gives the [far upper cutoff](../../ParticleTimeTravelAbove.lean). On the intervening window where the scaled delay exceeds $e^N$, the $O(\log N)$ reference crossing is negligible, and the delay is at most twice the delay at the reference mesh. The [reference second moment on this window vanishes](../../ParticleTimeTravelAboveDelay.lean) by the positive mesh result. Outside the window the [cubic tail](../../ParticleTimeFreeWindow.lean) bounds the cost of clipping the square at $r^2$ by $8C/r$ for $r\ge1$. Integrate the clipped part on $E$ and use $r^2\Pr(E)$. [Square integrability on each of the first finitely many rows](../../ParticleTimeModelUniform.lean) lets us enlarge the clipping level to cover those rows as well.

[`above_time_transfer_model`](../../ParticleTimeModelAbove.lean) upgrades any weak limit on this scale to first and second moments and variance. In $d<4b$ the root-population Gaussian conclusion holds for the entire range. For $d>4b$ and $N\delta_N\to\infty$ the moments on the $N^{2b/d}$ scale tend to zero. At $d=4b$ the uniform bound above applies even when the ratio diverges. The [time laws above the mesh](../../ParticleTimeBandEndpoint.lean) identify the additional critical variance $c^2 C/6$ and give the sharper scale in higher dimensions.

## Plan of the proof of (1)

A long run may have many changes of the family holding the best likelihood. We follow a single ancestor of a particle **at the end** of a finite prefix. All choices depending on this future endpoint are made after obtaining estimates simultaneous over the possible ancestors.

Divide the row into epochs of $2B$ births, with $B=N$ times a power of $\log N$ up to rounding. On most surviving epochs we will find a point near the midpoint ancestor, inside the midpoint likelihood cut and separated by at least an inverse power of $\log N$ from the final cut. All future points are in that final cut. The sum of distances traveled through every prefix is bounded by a power of $\log N$ times the number of these points, with an additive $e^{O(N)}$ allowance. [The deterministic estimate](time-separation.md#normalization-and-weighted-travel) then gives a bound linear in the starting radius.

The main probabilistic issue is to obtain these points even if a midpoint ancestor dies quickly. Two facts make this possible. A bounded test of the endpoint of a short ancestry controls visits to a bad record using the prior densities at the root and the endpoint. Also, as long as a family has any descendants after deletion, it can produce a new child using at least one eligible seed.

## 1. Transitions and exceptional starting states

Write $L$ for the likelihood, $f$ for the prior density, $g$ for the density of one Gaussian increment, and $Q<\infty$ for an upper bound on $g$. The proposal covariance is fixed and positive definite. Define a subprobability kernel by
$$
 P_x(dy)=g(y-x)\min(1,f(y)/f(x))\,dy.
$$
The accepted part of an attempt at deletion level $l$ is the restriction to $L(y)>l$. On rejection the current point is kept. Write $s_j$ and $b_j$ for the smallest and largest live likelihoods at completed event $j$. Both are nondecreasing. A highest label survives the deletion. Every birth either copies its seed or has a last accepted proposal above the deleted score. The sets $C_j=\{L\ge s_j\}$ are nested compact convex sets containing the minimizer $z$ of $V$. All of this holds on the row continued past the hit. We work on the [full-probability event](../../RecordTies.lean) that recorded points of equal likelihood coincide.

Let $\alpha=1/\log N$, with $N$ large. Define the [Borel improvement sets](../../ParticleTimeTravelKernel.lean)
$$
 H_0=\mathbb R^d,\qquad
 H_{i+1}=\{x:P_x(\{y:L(y)>L(x)\}\cap H_i)\ge\alpha\},
 \qquad 0\le i<T .
$$
Given any surviving seed in $H_T$, the [probability of improving](../../ParticleTimeTravelKernelGrowth.lean) is at least $\alpha^T$. Require $T$ consecutive accepted strict improvements into $H_{T-1},\ldots,H_0$. Each beats the deletion level even if the initial seed ties that level.

At an epoch start let $\ell_0$ denote the best live likelihood and define
$$
 A=\{y:L(y)>\ell_0,\ y\notin H_T\},\qquad \eta=e^{-N}.
$$
Call the start **exceptional** if any best label lies outside $H_T$ or some possible parent $x$ at the first birth has $P_x(A)\ge\eta$. A possible parent is a label that can survive the first deletion for at least one order. This includes all labels unless there is a unique worst label, which is then excluded. The [classification](../../ParticleTimeTravelExceptionalDefs.lean) is measurable before the first deletion.

**Exceptional epochs.** Let $B=\lceil N(\log N)^{T+2}\rceil$. By [`time_travel_exceptional`](../../ParticleTimeTravelExceptional.lean), there is a constant $D_1\ge1$ such that for all sufficiently large $N$, every starting event $j$ and every event $U$ measurable at $j$ consisting of exceptional starts,
$$
 \Pr(U\cap\{j+2B<K\})\le(1-e^{-D_1N})\Pr(U).
$$
This form applies to zero-probability histories as well. The argument uses three estimates.

* **Forcing a strict record.** Suppose a possible parent $x$ has $P_x(F)\ge\eta$ for a Borel set $F\subseteq\{L>\ell_0\}$. For every realized order, at least one survivor occupies site $x$ almost surely. Indeed, if the specified label is deleted, the victim under the order where it survived was a different label with the same minimum likelihood. The two sites coincide by the full-probability property of recorded ties. Thus [uniform survivor choice](../../ParticleTimeTravelExceptionalBirth.lean) gives the required site with probability at least $1/(N-1)$.

  Restrict $F$ to the open ball about $x$ of radius $c\sqrt N$ for fixed large $c$. The Gaussian tail outside is at most $\eta/2$ by the finite exponential moment of a small multiple of the squared norm. Require the first proposal to be accepted in this restricted set. Its volume is at least $\eta/(2Q)$. For the remaining $T-1$ attempts require only the raw proposals to land there. The displacement between any two points of the set is at most $2c\sqrt N$, so the [density lower bound](../../ParticleTimeTravelMotionLower.lean) throughout it is $\exp(-O(N))$. Both acceptance and rejection keep the walk there. With $T$ fixed, the [full walk](../../ParticleTimeTravelKernelForce.lean) therefore lands in $F$ with probability at least $p=e^{-C N}$ given this seed, with $C>0$ independent of $F$, the location and the order.

* **Reducing the number of improvements.** Apply this with $F=A$ if needed. Once a best site $x$ is outside $H_i$ for $1\le i\le T$, either $P_x\{L>L(x)\}\le2\alpha$ or the [improving mass outside](../../ParticleTimeTravelKernelWeak.lean) $H_{i-1}$ exceeds $\alpha$. In the second case repeat the construction with the current best as the seed and $F=\{L>L(x)\}\setminus H_{i-1}$. Its accepted mass exceeds $\alpha\ge\eta$, and the new best is outside $H_{i-1}$. Since $H_0$ is the whole space, at most $T$ further births are needed to reach the first case.

* **Agreement and holding.** Suppose the best site $x_j^*$ at event $j$ has improving mass at most $2\alpha$. In [`time_energy_reset`](../../ParticleTimeEnergyReset.lean) use the eligibility condition that label $i$ maximizes the likelihood and $P_{X_i(j)}\{L>L(X_i(j))\}\le 2\alpha$. For every event $U$ measurable at $j$ on which such a label exists this gives
  $$
   \Pr\bigl(U\cap\{\forall a,\ X_a(j+2N)=x_j^*\}\bigr)
      \ge 2 e^{-D_0N}\Pr(U),
  $$
  where $D_0$ depends only on the model. During exact agreement each attempted acceptance requires a strict improvement. Require all attempts to fail for
  $$
  m=\left\lceil N\left(1+\log\frac{1+\delta_N}{\delta_N}\right)\right\rceil=N\log N+O(N)
  $$
  births. The [holding factor](../../ParticleTimeTravelExceptionalHold.lean) is at least $(1-2\alpha)^{Tm}$. [The strict hit is then forced](../../ParticleTimeEnergyExit.lean).

The [finite-population proof](../../ParticleTimeTravelExceptionalSteps.lean) splits the current history event at each branch and uses the larger part, losing at most a factor of two. Including the initial split gives the hit probability lower bound
$$
 \left(\frac{p}{2(N-1)}\right)^{T+1}
 (1-2\alpha)^{Tm}\,2e^{-D_0N}
$$
times the probability of the exceptional starting event. Eventually $1-2\alpha\ge e^{-4\alpha}$ and $m\le4N\log N$, so the holding factor is at least $e^{-16TN}$. The [scale estimates](../../ParticleTimeTravelExceptionalScale.lean) give $T+1+2N+m\le2B$ and absorb all the factors into $e^{-D_1N}$. The row continues through the whole construction. Any earlier hit already satisfies the deadline.

## 2. The endpoint of a short ancestry

Use the [half-epoch length](../../ParticleTimeTravelCountRate.lean) and [radius](../../ParticleTimeTravelScales.lean)
$$
 B=\left\lceil N(\log N)^{T+2}\right\rceil,\qquad R=(\log N)^{T+4}.
$$
At a birth the child inherits the selected survivor's ancestry even if the location changes. Give each label length zero at the epoch start. A child takes its parent's length plus the sum of the norms of **all raw proposal increments** of this birth, including rejected attempts. The [running maximum](../../ParticleTimeTravelMotionDefs.lean) $D_e$ covers every path through any event of the epoch, including paths that later die out. For each terminal label, the sum of its displacements from start to midpoint and midpoint to end along its [actual ancestry](../../ParticleTimeTravelMotionPath.lean) is at most $D_e$.

**An exponential moment for travel.** Let $G$ be one Gaussian increment and $M_g=\mathbb E e^{\|G\|}$. [Fernique's theorem and independence](../../ParticleTimeTravelMotionRaw.lean) give $M_g<\infty$ and moment $M_g^T$ for the exponential of the raw length of one birth. Given the starting history $\mathcal F_e$,
$$
 \mathbb E(e^{D_e}\mid\mathcal F_e)\le N\exp(4M_g^T B/N).
 \tag{2}
$$
To prove this, start a total at $N$ and add the exponential of each newborn's ancestral length. This dominates the live sum of exponentials and the exponential of the running maximum. After the order is revealed, [averaging over the fresh seed and proposal block](../../ParticleTimeTravelMotionFresh.lean) gives the expected addition as $M_g^T$ times the survivor sum divided by $N-1$. All tied survivors contribute. The total therefore grows in conditional expectation by a factor at most $1+M_g^T/(N-1)\le e^{2M_g^T/N}$ per birth. [`time_motion_bound`](../../ParticleTimeTravelMotionBound.lean) proves this for any number of births from any completed event, tested on every measurable starting history. Taking $2B$ births gives (2).

**Avoiding the target at an ordinary start.** Each possible initial parent at $r$ lies outside $A$ and satisfies $P_r(A)\le\eta$. A unique worst label cannot be a parent at the first birth. Write $A_r=A\cap\overline B(r,R)$. There are constants $c,\beta>0$ depending only on the Gaussian proposal such that every current site $x$ satisfies
$$
 P_x(A_r)\le (1+f(r)/f(x))\,c e^{\beta R^2} P_r(A).
 \tag{3}
$$
Indeed $\min(1,f(y)/f(x))\le(1+f(r)/f(x))\min(1,f(y)/f(r))$. On $A_r$, $g(y-x)\le Q$ and [the Gaussian lower bound](../../ParticleTimeTravelMotionLower.lean) gives $g(y-r)\ge a e^{-\beta R^2}$ with $a>0$. [`time_motion_near`](../../ParticleTimeTravelMotionNear.lean) uses $c=(Q+1)/a$.

Set $q=e^{-R}+c e^{\beta R^2}\eta$. For each possible initial parent define a [bounded test](../../ParticleTimeTravelMotionScore.lean)
$$
 w_r(x)=q e^{\|x-r\|}(1+f(r)/f(x)),\qquad
 F_r(x)=
 \begin{cases}
 1 & x\in A,\\
 \min(1,w_r(x)) & x\notin A.
 \end{cases}
$$
For any deletion cut, the expected value of $F_r$ after one attempt from $x$ is at most $(2+M_g)F_r(x)$. This is immediate if $F_r(x)=1$. Otherwise $F_r(x)=w_r(x)$. A rejection contributes at most $F_r(x)$, while an accepted move into $A_r$ contributes at most $F_r(x)$ by (3). Outside $A_r$ we have $F_r(y)\le w_r(y)$, since $q e^R\ge1$. For $y=x+G$ the acceptance probability times $w_r(y)$ is at most $e^{\|G\|} w_r(x)$ by the triangle inequality and $\min(1,f(y)/f(x)) f(r)/f(y)\le f(r)/f(x)$. This gives the remaining term $M_g F_r(x)$.

Take [the minimum $F$](../../ParticleTimeTravelMotionTest.lean) over possible initial parents. At each current point choose a minimizing test. Monotonicity of the attempt operator gives the same one-attempt bound for $F$ and hence a factor $(2+M_g)^T$ for a whole birth. Every possible initial parent has $F\le 2q$ and every point in $A$ has $F=1$. Begin a [record sum](../../ParticleTimeTravelMotionRecord.lean) at $2Nq$ and add $F$ of every newborn. This covers the survivor sum at the first deletion and at all later deletions. The argument of (2) now gives the [visit bound](../../ParticleTimeTravelMotionVisit.lean)
$$
 \Pr(\text{a birth in }A\mid\mathcal F_e)
 \le 2N\exp\!\left(4(2+M_g)^T B/N\right)
       \left(e^{-R}+c e^{\beta R^2}\eta\right).
 \tag{4}
$$

[`time_travel_motion_ordinary`](../../ParticleTimeTravelMotionOrdinary.lean) adds the bound from (2) times $e^{-R}$ to (4) for the probability of a visit or excessive travel. With $\eta=e^{-N}$, eventually $\beta R^2+R\le N$ and each exponential prefactor including $N$ but excluding the leading $2$ is at most $e^{R/2}$. Thus the combined error is at most $(2(1+c)+1)e^{-R/2}=o(1)$. Also $\Pr(\|G\|\ge R)\le\alpha/4$ eventually. [The common error estimate](../../ParticleTimeTravelErrors.lean) uses $e^{-N}$ and applies uniformly over ordinary starting histories. No lower bound on the prior density at remote sites enters these estimates.

## 3. Progress of the entire cloud

Fix a nonexceptional starting history. Until the first birth in $A$, every live point better than $\ell_0$ belongs to $H_T$, and every surviving site with likelihood $\ell_0$ is the original best site. At every deletion at least one current highest label survives. Its location belongs to $H_T$ until the first violation. This statement allows the original best label itself to be deleted.

We count a violation as an alternative success in the following estimates. In particular we never condition the transition probabilities on avoiding $A$ in the future.

**[A count estimate](../../ParticleTimeTravelCount.lean).** Suppose $k$ labels meet a target and these labels cannot be deleted until all meet it. Stop counting at full success or at one of the stated alternative outcomes. Suppose at each step before stopping the conditional probability of increasing $k$ or stopping is at least $\lambda\max(1,k)/N$. Set $Z=1/(k+1)$ while counting and zero afterwards. A rise by one reduces $Z$ by the fraction $1/(k+2)$. Since $\max(1,k)/(k+2)\ge1/3$,
$$
 \mathbb E(Z_{\rm next}\mid\text{history})\le(1-\lambda/(3N))Z.
$$
The probability of still counting after $B$ births is at most $N e^{-\lambda B/(3N)}$, since $Z\ge1/N$ then.

**[First half](../../ParticleTimeTravelFirst.lean).** Count scores strictly above $\ell_0$, stopping also at a birth in $A$. If $k=0$, a current highest survivor can seed $T$ improvements. If $1\le k<N$, all $k$ counted sites survive deletion, each belongs to $H_T$, and any can seed $T$ improvements. Thus $\lambda=\alpha^T$ works. The error probability $N e^{-(\log N)^2/3}$ is $o(N^{-3})$. Except for a violation or this error, at the midpoint every score is strictly above $\ell_0$. This property persists. Until a violation every live site in the second half is now in $H_T$.

## 4. A point outside the final cut for every surviving family

Fix a midpoint history with all scores above $\ell_0$ and no violation. Denote the midpoint minimum score by $s$ and the midpoint cut by $C=\{L\ge s\}$. For each midpoint label at $x$, choose $q_x>s$ such that
$$
 \operatorname{Leb}\bigl(B(x,2R)\cap\{s\le L<q_x\}\bigr)
      =\varepsilon,\qquad \varepsilon=\alpha/(4Q).
 \tag{5}
$$
Such a level exists. From $x\in H_T$ the strictly improving proposal mass within radius $R$ is at least $3\alpha/4$, so the portion of $C$ in the ball has volume at least $3\varepsilon$. All likelihood levels have zero Lebesgue volume by strict convexity of $V$ and uniqueness of the minimizer. The left side varies continuously from zero to at least $3\varepsilon$ as the upper level increases to one. The first level reaching $\varepsilon$ is measurable by monotonicity and comparison at rational levels. The [measurable definition](../../ParticleTimeTravelCountLevel.lean) includes the level one as a fallback when the required volume cannot be attained.

**If a descendant of this label remains at the end, the final minimum score is at least $q_x$**, apart from the error estimated below. In the [second half](../../ParticleTimeTravelSecond.lean) count scores at least $q_x$, stopping also at extinction of the specified family, a birth in $A$, or a breach of the cumulative bound $R$ on any path so far. For $k\ge1$ before stopping all $k$ counted labels survive and can seed $T$ improvements. When $k=0$, after deletion either the family is extinct or at least one eligible descendant remains. Its location $y$ is in $H_T$ and within $R$ of $x$. The first attempt from $y$ has probability at least $\alpha$ of an accepted strict improvement into $H_{T-1}$. Ignore proposals with increment larger than $R$ and those with score below $q_x$. The latter among the remaining improvements have mass at most $Q\varepsilon$, by (5) and $L(y)\ge s$. This leaves at least $\alpha/2$. Requiring the remaining $T-1$ strict improvements through the successive sets gives a chance at least $\alpha^T/(2N)$ per birth including the seed choice, or extinction has already occurred.

The count estimate with $\lambda=\alpha^T/2$ bounds the probability of still counting by $N e^{-(\log N)^2/6}$. Union over the $N$ midpoint labels. Together with (2) and (4), this shows that with conditional probability $1-o(1)$ given a nonexceptional start, $D_e\le R$ and every family present at the end has final minimum at least its midpoint level $q_x$. The estimates applied up to a violation or excessive travel bound the probability of failure **and** no such interruption. The unconditional costs of the interruptions are added just once.

**[Separation](../../ParticleTimeTravelCountTube.lean).** For a nonempty closed convex set $F$, the volume in $B(x,2R)$ outside $F$ and within distance $u$ of it is at most $C_d u R^{d-1}$. Indeed, at an exterior point $y$ let $n_y$ be the unit vector from its closest point in $F$ towards $y$. Choose the first signed coordinate vector $v$ in a fixed ordering with $n_y\cdot v\ge1/\sqrt d$. This partitions the exterior measurably since projection onto $F$ is continuous. If $y'=y+t v$ with $t>0$ belongs to the same part of the tube, the supporting plane at the projection of $y$ gives
$$
 \operatorname{dist}(y',F)\ge\operatorname{dist}(y,F)+t/\sqrt d .
$$
The length on each line in that direction is at most $\sqrt d\,u$. Integrate over the orthogonal projection of the ball and sum over $2d$ choices. [Lean](../../ParticleTimeTravelCountTube.lean) rescales the observation ball to radius two and packs disjoint translates along signed coordinate directions. The convex function used in that argument is distance to the cut. The proof requires no symmetry of $V$.

Take $F$ to be the final cut and $u=\varepsilon/(2C_d R^{d-1})$. Once the final minimum reaches $q_x$, every point in the strip (5) lies outside $F$. Its volume exceeds the tube bound $\varepsilon/2$, so [some point of that strip](../../ParticleTimeTravelCountPoint.lean) lies at distance at least $u$ from $F$. We only use the existence of these points. They do not enter the random transition rules.

Call an epoch [**good**](../../ParticleTimeTravelGood.lean) if all four conditions hold. The failure probability is only charged at ordinary starts.

1. No birth in the epoch lands in $A$.
2. The midpoint minimum exceeds the initial best $\ell_0$.
3. $D_e\le R$.
4. For every midpoint label with a descendant at the end, the final minimum is at least the level $q_x$ chosen for that label.

All four tests are measurable at the end of the epoch. At a nonexceptional start the [conditional probability of failure](../../ParticleTimeTravelFailure.lean) is uniformly $o(1)$. The bounds in (2), (4) and the two count estimates are independent of the starting locations.

## 5. Simultaneous control of all prefixes

Number the epochs from zero. Let $I_i$ indicate an exceptional start, $F_i$ indicate a nonexceptional epoch which fails to be good, and $D_i$ denote the travel maximum in (2). Write $\gamma=e^{-D_1N}$. For all sufficiently large $N$ the following three processes in $j$ are nonnegative supermartingales for the histories at epoch boundaries, each with initial value at most one. They are given by
$$
 \begin{aligned}
 &\mathbf1_{\{K>2Bj\}}\exp\left(\gamma\sum_{i<j}I_i\right),\\
 &\exp\left(\sum_{i<j}F_i-j/4\right),\\
 &\exp\left(\sum_{i<j}D_i-Rj\right).
 \end{aligned}
$$
For the first use $(1-\gamma)e^\gamma\le1$ and the conditional chance of hitting on an exceptional epoch. For the second use $\mathbb E(e^{F_i}\mid\mathcal F_i)=1+(e-1)o(1)\le e^{1/4}$. For the third use (2).

By the [simultaneous prefix bound](../../ParticleTimeTravelPrefix.lean), the probability that any one process ever exceeds $e^{3N^2}$ is at most $e^{-3N^2}$, by stopping at the first crossing up to a deterministic horizon and then letting the horizon increase. Outside a set of probability at most $3e^{-3N^2}$, for every $j$ with $2Bj<K$ the number $G_j$ of good epochs among the first $j$ therefore satisfies
$$
 G_j\ge 3j/4-3N^2(1+\gamma^{-1}),\qquad
 \sum_{i<j}D_i\le Rj+3N^2 .
 \tag{6}
$$

## 6. From a surviving path to the time bound

Work on the event of (6). For $K>2B$ fix $m$ with $2B(m+1)<K$, reserving one epoch of the travel bound. [Trace any label at event $2Bm$](../../ParticleTimeTravelStep.lean) back to event zero. Form a sequence $a_0,\ldots,a_m$ translated by $-z$, with $a_0$ its initial site minus $z$. For epoch $i<m$, use as $a_{i+1}+z$ the point supplied in Section 4 for the midpoint ancestor if the epoch is good, and that ancestor's actual location otherwise. The ancestor has a descendant at the epoch end. All selected points belong to their midpoint cuts. With $u_0=0$ and $u_{i+1}=u$ on good epochs, zero otherwise, nesting gives
$$
 \operatorname{dist}\bigl(a_i,\operatorname{conv}\{0,a_{i+1},\ldots,a_m\}\bigr)\ge u_i .
$$
For a good epoch, its final cut contains every later midpoint cut and hence every later selected point. It also contains $z$. Convexity gives the inclusion of the entire hull after translation.

Set $D_{-1}=0$ and $w_i=D_i+D_{i-1}+4R$ for $0\le i\le m$. For $i<m$, each endpoint of the step from $a_i$ to $a_{i+1}$ lies within $2R$ plus its own epoch's travel bound of the common boundary site, so $\|a_{i+1}-a_i\|\le w_i$. This [accounting](../../ParticleTimeTravelBudget.lean) charges each epoch at most twice. Through $j\le m+1$ terms it gives $\sum_{i<j}w_i\le 6Rj+6N^2$. For $1\le j\le m+1$, the separation sum up to $j$ is $uG_{j-1}$. Set $J=3N^2(1+\gamma^{-1})$. Multiply the count bound in (6) at $j-1$ by $8R$ to obtain $6Rj\le 8RG_{j-1}+8RJ+6R$. Since $G_{j-1}\ge0$, we can increase the first term to $L_*uG_{j-1}$ even when the lower bound in (6) is negative. Thus
$$
 \sum_{i<j} w_i\le H+L_*\sum_{i<j}u_i,\qquad
 L_*=\max(1,8R/u),\qquad
 H=8R(1+3N^2(1+\gamma^{-1}))+6N^2.
 \tag{7}
$$
This also holds at $j=0$. We have $H=e^{O(N)}$ and $L_*=O((\log N)^c)$ for a fixed model-dependent $c$.

By [the deterministic prefix estimate](time-separation.md#an-additive-allowance-on-prefixes) there is a fixed polynomial $P_d$ such that
$$
 uG_m=\sum_i u_i
 \le (1+H+\|a_0\|)\exp(P_d(L_*)).
$$
In fixed dimension $P_d(L_*)=o(N)$, regardless of the degree. Lean uses the sufficient bound $P_d(L_*)\le C N$ from [`meshTravelBound_of_steps`](../../ParticleTimeTravelAggregate.lean) and the [scale choices](../../ParticleTimeTravelChoices.lean). Also $u^{-1}$ is at most a power of $\log N$ times a constant and $\|a_0\|\le R_0+\|z\|$. Equation (6) now implies $m\le e^{O(N)}(1+R_0)$ uniformly over these prefixes. For $K>2B$ take $m=\lfloor(K-1)/(2B)\rfloor-1$. The [deterministic stopping bound](../../ParticleTimeTravelHorizon.lean) uses $K\le2B(m+2)$ and treats $K\le2B$ directly. Absorbing the factor into the exponential gives (1), since $3e^{-3N^2}\le e^{-N^2}$ eventually.

The [assembly of the epoch estimates](../../ParticleTimeTravelAssembly.lean) and [the final bound](../../ParticleTimeTravelBound.lean) use the original sampler throughout. The initial spatial moment enters the passage from (1) to the moment limits. All the estimates for an epoch were uniform in the starting history up to the full-probability convention for ties.
