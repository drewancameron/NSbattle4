# How far can a sequence of separated points travel?

**28 December 2026.** This note proves the deterministic estimate used in [the travel argument for positive mesh moments](time-travel.md). For points in the unit ball with separations at most one, total separation is bounded by a polynomial in the ratio $L$ of travel to separation, in each fixed dimension $d$. Without a prescribed enclosing ball, separation from the origin as well as from later points gives an upper bound of order $\exp(\operatorname{poly}_d(L))$ times the starting scale. A planar construction gives a lower bound exponential in $L$. The optimal exponent is unresolved.

Lean proves the [aggregate estimate](../../ParticleTimeSeparationAggregate.lean) and the [bound with an additive allowance on every prefix](../../ParticleTimeSeparationPrefix.lean). The [formal proof](#the-lean-proof) uses the same dimension reduction and averages the progress of a fixed direction over the unit ball. The planar example is analytical. The [last section](#use-in-the-travel-argument) explains how points from the sampler enter the estimate.

## The two bounds

Let $x_0,\ldots,x_{m-1}\in\mathbb R^d$ with $m,d\ge1$. Give index $i$ a separation $u_i\ge0$ and a travel allowance $w_i\ge0$, with $\|x_{i+1}-x_i\|\le w_i$ for $i+1<m$. Usually $w_{m-1}=0$. Write
$$
 S=\sum_i u_i,\qquad T=\sum_i w_i,\qquad
 T_{ij}=\sum_{i\le l<j}w_l,\qquad
 D=\max_{i,j}\|x_i-x_j\|.
$$
For fixed $d$ the constants $c_d(L),\eta_d(L)>0$ below have reciprocals bounded by polynomials in $L\ge1$.

**Aggregate travel.** Suppose $T\le LS$. For each $i$ with $u_i>0$, suppose some unit vector $n_i$ satisfies
$$
 n_i\cdot(x_i-x_j)\ \ge\ u_i-\eta_d(L)T_{ij}\qquad(j>i).
 \tag{1}
$$
Then
$$
 c_d(L)S\ \le\ D+\max_i u_i.
 \tag{2}
$$
With the error term omitted, the separation condition for $i<m-1$ says that $x_i$ is at distance at least $u_i$ from the convex hull of the later points. The error in (1) allows projection onto a lower dimensional space in the proof.

**Travel from a starting point.** Suppose instead that
$$
 \operatorname{dist}\bigl(x_i,\operatorname{conv}\{0,x_{i+1},\ldots,x_{m-1}\}\bigr)\ge u_i
 \qquad(0\le i<m).
 \tag{3}
$$
If each $w_i\le L u_i$, then for any $R>0$ with $R\ge\|x_0\|$,
$$
 R+LS\ \le\ R\exp\!\left(\frac{3L}{c_d(2L)}\right).
 \tag{4}
$$
In particular, unit separations in (3) and steps of length at most $L$ give this bound with $S=m$ if $w_{m-1}=0$. Here the last separation requires $\|x_{m-1}\|\ge1$. The [normalization argument](#normalization-and-weighted-travel) also allows aggregate travel at the varying spatial scale and an additive allowance on all prefixes.

## A certificate of separation

We prove something stronger than (2). There exist an index $p$ and coefficients $\alpha_i\ge0$ with $\sum_i\alpha_i\le1$ such that
$$
 F(p,\alpha)=\sum_i\alpha_i\bigl(n_i\cdot(x_p-x_i)+u_i\bigr)\ \ge\ c_d(L)S.
 \tag{5}
$$
Each summand in parentheses is at most $D+\max_i u_i$, proving (2). The vector $v=\sum_i\alpha_i n_i$ belongs to the unit ball. Averaging over such vectors will let us combine certificates on consecutive blocks.

If $S=0$, use all zero coefficients. Otherwise discard all indices of zero separation, charging the intervening travel to the step between retained indices. Specifically for consecutive retained $i<j$ use $T_{ij}$ for this step and use zero at the final retained index. The total travel can only decrease, the errors in (1) between retained indices are unchanged, and a certificate extends by zero coefficients. From now on assume all $u_i>0$.

### Constants

Use induction on $d$. For $d=1$ put $a=1$ and $\theta=1/2$. For $d\ge2$ put
$$
 a=c_{d-1}(16L),\qquad
 \theta=\min\!\left(\frac12,\frac{\eta_{d-1}(16L)}4,\frac{a}{128L}\right).
$$
In both cases define
$$
 \gamma=\frac a8,\qquad
 q=\frac1{d!}\left(\frac{\gamma\theta}{64L}\right)^d,\qquad
 c_d(L)=\frac{\gamma q}8,\qquad
 \eta_d(L)=\min\!\left(\theta,\frac{\gamma q}{16L}\right).
$$
These constants are positive and at most one. Induction gives the asserted polynomial bounds on their reciprocals.

### The first block spanning all directions

Read the normals in order. Starting at the first unused index, end a block $B$ at the first index for which
$$
 \max_{i\in B}|e\cdot n_i|\ge\theta\qquad\text{for every unit vector }e.
 \tag{6}
$$
Begin again just after that index. Call the blocks satisfying (6) complete. There is at most one remaining nonempty incomplete block at the end. For an interval $I$ write $S_I=\sum_{i\in I}u_i$ and $T_I=\sum_{i\in I}w_i$, including the travel allowance at its last index.

We use only blocks with $T_B\le8LS_B$. The discarded blocks together have separation at most $S/8$. On every retained block we first find a certificate supported on the block, with $p\in B$ and
$$
 F(p,\alpha)\ge\gamma S_B.
 \tag{7}
$$

For a complete block write $k$ for its last index. If $u_k\ge S_B/2$, take $p=k$ and $\alpha_k=1$ with all other coefficients zero. This includes every block when $d=1$, since a single unit normal satisfies (6) in that dimension.

In the remaining cases let $I=B\setminus\{k\}$ for a complete block and $I=B$ for an incomplete block. We have $d\ge2$, $S_I\ge S_B/2$, $T_I\le16LS_I$ and (6) fails on $I$. Choose a unit $e$ witnessing this failure. Let $P$ denote orthogonal projection onto $e^\perp$. For $i\in I$ put
$$
 h_i=\|Pn_i\|\ge\sqrt{1-\theta^2}\ge1/2,\qquad n_i'=Pn_i/h_i.
$$
The projected points still obey the travel allowances. For $i<j$ in $I$,
$$
 n_i'\cdot(Px_i-Px_j)
 \ \ge\ \frac{u_i-(\eta_d(L)+\theta)T_{ij}}{h_i}
 \ \ge\ u_i-\eta_{d-1}(16L)T_{ij}.
$$
Indeed the omitted component of $n_i$ has norm at most $\theta$, and $2(\eta_d(L)+\theta)\le4\theta\le\eta_{d-1}(16L)$.

Apply (5) in dimension $d-1$ at $16L$. Let $p\in I$ and $\alpha_i'$ give the projected deficit at least $a S_I$. Set $\alpha_i=\alpha_i'/(2h_i)$ on $I$ and zero elsewhere. Their sum is at most one. Since $\|x_p-x_i\|\le T_I$ on $I$,
$$
 \begin{aligned}
 F(p,\alpha)
 &=\frac12\sum_{i\in I}\alpha_i'
  \left(n_i'\cdot(Px_p-Px_i)
       +\frac{u_i}{h_i}
       +\frac{(n_i-Pn_i)\cdot(x_p-x_i)}{h_i}\right)\\
 &\ge \frac a2 S_I-\theta T_I
 \ \ge\ \left(\frac a4-8L\theta\right)S_B
 \ \ge\ \gamma S_B.
 \end{aligned}
$$
This proves (7). If a retained incomplete block has $S_B\ge S/4$, its certificate proves (5) for the full sequence. Otherwise the retained complete blocks have total separation at least $S/2$.

### A common vector for many blocks

In a complete block the convex hull of $0$ and the normals contains a simplex of volume at least $\theta^d/d!$. To choose its $d$ nonzero vertices, take a unit vector perpendicular to the span of those already chosen and use (6) to pick a normal of distance at least $\theta$ from that span. The determinant is the product of these successive distances.

Fix the certificate $(p,\alpha)$ from (7), and let $v_B=\sum_i\alpha_i n_i$. A point of the simplex has the form $\sum_i\beta_i n_i$ with $\beta_i\ge0$, $\sum_i\beta_i\le1$, supported on $B$. For $\lambda=\gamma/(32L)$ use the coefficients $(1-\lambda)\alpha+\lambda\beta$. At the same index $p$ they give
$$
 F\bigl(p,(1-\lambda)\alpha+\lambda\beta\bigr)
 \ \ge\ (1-\lambda)\gamma S_B-\lambda T_B
 \ \ge\ \frac{\gamma}2 S_B.
 \tag{8}
$$
Here $F(p,\beta)\ge-T_B$ by the travel bound inside the block. The new vectors fill a simplex obtained by scaling the first simplex about $v_B$ by $\lambda$. Its volume is at least $(\lambda\theta)^d/d!$, a fraction at least $q$ of the cube $[-1,1]^d$. All vectors lie in that cube.

Average over this cube the sum of $S_B$ over retained complete blocks whose scaled simplex contains the chosen vector. Some $v$ belongs to scaled simplices of blocks with combined separation at least $qS/2$. List these blocks in chronological order as $B_1,\ldots,B_r$. For each $B_j$ choose a certificate from (8) with coefficients $\alpha^j$ realizing the **same** vector $v$. Write
$$
 b_j=\sum_{i\in B_j}\alpha_i^j(n_i\cdot x_i-u_i),\qquad
 v\cdot x_{p_j}-b_j\ge\frac{\gamma}{2}S_{B_j}.
$$
For $j<r$, apply (1) with later point $x_{p_{j+1}}$ and average using the coefficients $\alpha^j$. If $l_j$ is the first index of $B_j$, this gives
$$
 v\cdot x_{p_{j+1}}\le b_j+\eta_d(L)T_{l_j,p_{j+1}}.
$$
The travel intervals in the error overlap at most twice. Summing and cancelling the intermediate projections yields
$$
 v\cdot x_{p_1}-b_r
 \ \ge\ \frac{\gamma}{2}\sum_{j=1}^r S_{B_j}-2\eta_d(L)T
 \ \ge\ \left(\frac{\gamma q}{4}-2L\eta_d(L)\right)S
 \ \ge\ c_d(L)S.
$$
The left side is $F(p_1,\alpha^r)$. This proves (5) and completes the induction.

## The Lean proof

Import `ParticleTimeSeparationAggregate` and open `ParticleReview.Shrinking`. For a [`SeparationChain`](../../ParticleTimeSeparationChain.lean) with cumulative travel $t_j$, put $T=t_m-t_0$ after indexing its points from $0$ to $m-1$. Let $H\ge0$ bound each individual deficit $n_i\cdot(x_p-x_i)+u_i$ over all $p$ and every $i$ with $u_i>0$. In particular one can use $H=D+\max_i u_i$. The theorem [`time_separation_aggregate_chain d`](../../ParticleTimeSeparationAggregate.lean) supplies a monomial $P_d(L)=A_d L^{k_d}$ with $A_d\ge1$. Whenever $T\le LS$ and $0\le\eta\le1/P_d(L)$ in (1), it gives $S\le P_d(L)H$. This proves (2) with both constants equal to $1/P_d(L)$.

**Choosing a single term.** The expression in (5) is a convex combination of the individual deficits and zero. For a positive lower bound, one individual deficit must reach that bound. The [formal proof on a short block](../../ParticleTimeSeparationWitness.lean) argues by contradiction. If all the deficits are at most $\gamma S_B$, the [projected chain](../../ParticleTimeTravelProject.lean) on the nearly coplanar part $I$ has discount $2(\eta+\theta)$ and deficit bound $2(\gamma S_B+\theta T_I)$. Put
$$
 P_0(L)=1,\quad B=P_{d-1}(16L),\quad M=128LB,\quad
 \theta=1/M,\quad\gamma=1/(8B),\quad P_d(L)=M(4dM^2)^d.
$$
In dimension zero there can be no positive separation with a unit normal. In higher dimensions $2(\eta+\theta)\le4/M\le1/B$. For $T_B\le8LS_B$ the induction hypothesis forces $S_I\le 3S_B/8$, contradicting the choice $S_I\ge S_B/2$ when $S_B>0$.

**A ball of directions.** The [inner ball lemma](../../ParticleTimeTravelInner.lean) gives a ball of radius $\theta/(2d)$ inside the convex hull of zero and the active normals of a complete block. Here (6) ranges over indices of positive separation. [Mixing](../../ParticleTimeSeparationMix.lean) at weight $\theta/2=\gamma/(32L)$ gives (8) on a ball of radius $\theta^2/(4d)$ in the unit ball.

**Chaining by integration.** For a direction $v$, the [maximum at index $a$](../../ParticleTimeSeparationChain.lean) is
$$
 F_a(v)=\max_{0\le j<m}\left(v\cdot x_j-
 \begin{cases}\eta t_j & j\ge a,\\ H+\eta t_m & j<a.\end{cases}\right)
$$
This is nonincreasing in $a$, with total drop at most $H+\eta T$. On the ball just constructed for a block $[a,b)$, the inequalities (1) and the global deficit bound give
$$
 (\gamma/2)S_B\le F_a(v)-F_b(v)+\eta(t_b-t_a).
$$
[Averaging](../../ParticleTimeSeparationAverage.lean) over the unit ball pays $\delta S_B$ for the block, where $\delta=(\theta^2/(4d))^d\gamma/2=8L/P_d(L)$. The [successive block argument](../../ParticleTimeSeparationBlocks.lean) charges blocks of excess travel at rate $\delta/(8L)$ and allows an extra $H$ for the final incomplete block. It gives
$$
 \delta S\le 2H+\left(2\eta+\frac{\delta}{8L}\right)T.
$$
Multiplying by $P_d(L)$ gives $8LS\le2P_d(L)H+3LS$, sufficient for $S\le P_d(L)H$.

The [unit ball reduction](../../ParticleTimeTravelUnit.lean) `time_travel_unit` uses $H=3$ and $\eta=0$. A nonzero normal of norm at most one can be rescaled to unit norm. If a zero normal witnesses positive separation, the point must be last and any unit normal works. The wrapper [`time_separation_aggregate`](../../ParticleTimeTravelAggregate.lean) gives the unit ball estimate used below.

## Normalization and weighted travel

Assume (3). For $u_i>0$ let $n_i$ be the unit vector pointing from the nearest point of the specified convex hull to $x_i$. The projection inequality for a closed convex set gives the condition [`TimeSeparation`](../../ParticleTimeSeparationNormalize.lean) used in Lean,
$$
 n_i\cdot x_i-u_i\ge0,\qquad
 n_i\cdot x_j\le n_i\cdot x_i-u_i\quad(j>i).
 \tag{9}
$$
Conversely (9) implies (3) by linearity and Cauchy–Schwarz.

Fix $R>0$ with $R\ge\|x_0\|$. Define
$$
 R_i=R+\sum_{l<i}w_l\quad(0\le i\le m),\qquad
 y_i=x_i/R_i,\qquad U_i=u_i/R_i,\qquad W_i=w_i/R_i\quad(i<m).
$$
By the triangle inequality $\|y_i\|\le1$, and (3) gives $U_i\le1$. Since $R_j\ge R_i$ for $j>i$, (9) implies
$$
 n_i\cdot y_j\le\frac{n_i\cdot x_i-u_i}{R_j}
 \le\frac{n_i\cdot x_i-u_i}{R_i}=n_i\cdot y_i-U_i .
$$
The sign in (9) is the reason for including the origin in (3). No monotonicity of $\|x_i\|$ is needed. Also
$$
 \|y_{i+1}-y_i\|
 \le\frac{\|x_{i+1}-x_i\|}{R_i}
   +\|x_{i+1}\|\left(\frac1{R_i}-\frac1{R_{i+1}}\right)
 \le 2W_i.
$$

Suppose $\sum_i W_i\le L\sum_i U_i$. Apply (2) to $y_i$ with allowances $2W_i$ and parameter $2L$. It gives
$$
 \sum_i U_i\le \frac{3}{c_d(2L)},\qquad
 \log\frac{R_m}{R}
 =\sum_i\log(1+W_i)\le\sum_i W_i\le\frac{3L}{c_d(2L)}.
 \tag{10}
$$
If each $w_i\le L u_i$, we can enlarge the allowances to $L u_i$ before defining $R_i$. This yields (4).

## An additive allowance on prefixes

In Lean, [`time_separation_prefix_bounds`](../../ParticleTimeSeparationPrefix.lean) gives both conclusions of (11), and `time_separation_prefix` selects the initial radius. Both use the [normalized estimate](../../ParticleTimeSeparationNormalize.lean) with the [unit ball bound](../../ParticleTimeTravelAggregate.lean) at $2L+2$.

Assume (3), fix $L\ge1$ and take $R>0$ with $R\ge\|x_0\|$. Suppose that for every $0\le j\le m$,
$$
 \sum_{i<j}w_i\le H+L\sum_{i<j}u_i,\qquad 0\le H\le R.
$$
Write $A_j=\sum_{i<j}(w_i-Lu_i)$. Summation by parts against the decreasing weights $1/R_i$ gives
$$
 \sum_i (W_i-LU_i)=\frac{A_m}{R_{m-1}}
   +\sum_{i=1}^{m-1}A_i\left(\frac1{R_{i-1}}-\frac1{R_i}\right)
 \le\frac H R\le1.
$$
Put $Q=3/c_d(2L+2)\ge1$. If $\sum_i U_i\ge1$, (10) applies at $L+1$, giving $\sum_i U_i\le Q$. Otherwise this bound holds directly. Thus
$$
 \log(R_m/R)\le\sum_i W_i\le (L+1)Q
$$
in both cases. Since $S=\sum_i R_i U_i\le R_m\sum_i U_i$, we obtain
$$
 \boxed{\quad R+T\le R\exp((L+1)Q),\qquad
 S\le R Q\exp((L+1)Q).\quad}
 \tag{11}
$$
Taking $R=1+H+\|x_0\|$ gives
$$
 S\le (1+H+\|x_0\|)\exp\!\bigl((L+2)Q\bigr).
$$
The exponent is bounded by a polynomial in $L$ for fixed $d$. This conclusion permits zero separation on some steps and does not require a bound on each individual ratio $w_i/u_i$.

**A single unweighted total does not suffice for (4).** In dimension one take the sequence $1,-M,-M+1,\ldots,-1$ for an integer $M\ge2$. All separations in (3) can be one. Total travel is $2M$, at most twice the total separation $M+1$, although the starting radius is one and $M$ is arbitrary. The first step consumes nearly half the total travel.

## Exponential growth in the plane

Take $h\ge4$ and $M=\lfloor\exp(h/2-1)\rfloor$. For $0\le i\le M$ put
$$
 t_i=h(i+1),\qquad
 s_i=1-\frac2h\sum_{j=1}^i\frac1j,\qquad
 x_i=(t_i,t_i s_i).
$$
Since $\sum_{j=1}^M1/j\le1+\log M\le h/2$, the slopes decrease from one and stay nonnegative. For $i<M$, the origin and all later points lie in the half-plane $v-s_{i+1}u\le0$ in coordinates $(u,v)$. The distance of $x_i$ to this half-plane is
$$
 \frac{t_i(s_i-s_{i+1})}{\sqrt{1+s_{i+1}^2}}
 =\frac{2}{\sqrt{1+s_{i+1}^2}}\ge\sqrt2.
$$
The final point has norm at least $h$. Thus (3) holds with every $u_i=1$. The increments are $(h,h s_{i+1}-2)$, all of norm at most $L=\sqrt2 h$. Yet $\|x_0\|=L$ and the number of points is $M+1>\exp(L/(2\sqrt2)-1)$. No polynomial in $L$ times $1+\|x_0\|$ can bound this number in dimension two. The same construction embeds in every higher dimension.

## Use in the travel argument

The [probabilistic argument](time-travel.md) traces one ancestral path backwards from the end of a prefix of epochs. Start the sequence at its initial site and translate the minimizer of the potential to the origin. For a good epoch, use a witness near the midpoint ancestor, inside the convex likelihood cut at the midpoint and at distance at least $u>0$ from the final cut of that epoch. For other epochs use the midpoint site itself. The nested cuts contain the origin and the final cut of each good epoch contains every later point. This gives (3) with separation $u$ for each good epoch and zero elsewhere, including at the initial site.

Bounds on ancestral travel and the number of good epochs supply the prefix inequalities. In (11), $S$ then equals $u$ times the number of good epochs. When $L$ grows at most as a fixed power of $\log N$, the exponent $(L+2)Q$ is $o(N)$ in fixed dimension. The estimates on the probability of the required events and the transfer to stopping-time moments are in [the travel argument](time-travel.md).
