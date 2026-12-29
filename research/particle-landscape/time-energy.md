# Positive mesh moments with unrestricted likelihood potentials

**28 December 2026.** Every likelihood potential allowed by `Model` gives convergence of the first two scaled time moments for every nondegenerate Gaussian prior. A broader result covers priors with a convex negative log density and a superlinear power lower bound. A separate application covers the [heavy-tailed anisotropic example](time-volume.md#what-the-tail-tests-miss) even though both earlier prior tail tests fail there. The [Lean proof for **all** priors in `Model`](time-travel.md) uses the [radius criterion](#the-radius-criterion-for-arbitrary-priors) below. The [travel estimate](../../ParticleTimeTravelBound.lean) is proved.

[Public calls](CheckExtensions.lean#L8) · [Moment formulas](time-moments.md#at-the-population-mesh) · [Earlier volume estimate](time-volume.md) · [Proof plan](../../ParticleTimeEnergyRadiusMesh.lean)

## Which theorem to use

Import `ParticleExtensions` and open `ParticleReview.Shrinking`. Use the original Gaussian sampler with $N=n+2$, $T$ attempts per birth, all tied survivors and fresh deletion order. Write $K$ for the first strict uncapped hit after replacement, $\tau_N=K/N$, and $t_N>0$ for the exact crossing solving `remainderCentre M (t n) = δ n * deadCentre M (t n)`. Assume $\delta_N>0$ and $N\delta_N\to\rho>0$. Put
$$
 p=\min(1/2,2b/d),\qquad X_N=N^p(t_N-\tau_N).
$$

Given `h : MeshEnergy M E`, use the [moment theorems](../../ParticleTimeEnergyMesh.lean) below.

| Range | Lean call | Conclusion |
| --- | --- | --- |
| $d\ge4b$, $V(x_*)=0$ | `mesh_time_moments_of_energy M hx hδ hr hρ ht hdim h` | `TimeMoments` for $X_N$ and `meshEndpointLaw M x hr` |
| Same | `mesh_time_bias_variance_of_energy M hx hδ hr hρ ht hdim h` | Explicit scaled bias and actual variance of $\tau_N$, including the Gaussian term at equality |
| $d<4b$ | `mesh_time_gaussian_moments_of_energy M hδ hr hρ ht hlt h` | `TimeMoments` for $X_N$ and the centered normal of variance $V_\infty/Z^2$ |

[`TimeMoments`](../../ParticleTimeMomentScale.lean) includes convergence of means, second moments and variances with square integrability. [All positive absolute moments](../../ParticleTimeHoldLaw.lean) are finite on each row for every model. The conclusions here concern the limits of the first two.

### Priors that work for every potential

Write $p_\pi$ for the prior density. Each entry gives `h` directly, with no growth or symmetry hypotheses on $V$ beyond `Model`.

* [`meshEnergy_gaussian M L z hc hp`](../../ParticleTimeEnergyMesh.lean) assumes $p_\pi(y)=c\exp(-\|L(y-z)\|^2)$ with $c>0$ and $L$ an invertible continuous linear map. The center $z$, covariance of this prior, proposal covariance and minimizer of $V$ can be chosen independently.
* [`meshEnergy_log_concave M hcv z hz hA hb hβ hg hc hp`](../../ParticleTimeEnergyPrior.lean) assumes $p_\pi=c\exp(-E)$ with $c>0$, $E$ convex, $E(z)=0$ and $\|y-z\|\le A\max(1,E(y))^\beta$ for $A>0$ and $0<\beta<1$. For $E(y)\ge a\|y-z\|^2$, $a>0$, use `meshEnergy_quadratic_lower M hcv z hz ha hg hc hp`.
* [`meshEnergy_convex`](../../ParticleTimeEnergyPrior.lean) allows any measurable convex $E$ with $E(z)=0$, the same growth bound and the density ratio below. [`meshEnergy_linear`](../../ParticleTimeEnergyMesh.lean) takes just the ratio for $E(y)=\|L(y-z)\|^2$. For example, multiplying the Gaussian density by a factor bounded above and bounded away from zero preserves that ratio up to a constant.

The energy belongs to the argument for controlling the prior. One does not have to relate its level sets to those of the likelihood in these applications.

## The three estimates

[`MeshEnergy M E`](../../ParticleTimeEnergyProfile.lean) asks for measurable $E$ and the following bounds. Constants are independent of the row.

1. **Density ratio.** Whenever $E(y)>E(x)$,
   $$
   p_\pi(y)\le p_\pi(x) C(1+\|y-x\|)^k e^{E(x)-E(y)},\qquad C,k\ge0.
   $$
2. **Proposal mass in an energy interval.** For a raw proposal increment $G$, some $C',s>0$ give, uniformly in $x$ and $1\le w\le h/2$,
   $$
   \Pr\bigl(|E(x+G)-h|\le w\bigr)\le C'w/(\sqrt h)^s.
   $$
3. **Region for strict records.** For every $B>0$ there is an $F>0$ such that eventually a deterministic measurable set of volume at most $e^{FN}$ contains every $y$ with $E(y)\le3e^{BN}$ and $L(y)>L(x)$ for some $\|x\|\le e^N$. By `meshEnergy_of_growth` it suffices that the whole energy sublevel have this volume bound.

**Convex energies.** The power bound on $\|y-z\|$ gives [the volume bound](../../ParticleTimeEnergyCoercive.lean) immediately. For the proposal estimate take $E(y)\in[h-w,h+w]$. Continuing along the ray from $z$ to $y$ by $(6w/h)(y-z)$ raises the energy above $h+w$ by convexity. This displacement belongs to the convex hull of the $2d$ signed coordinate steps of length $t=12dAw/h^{1-\beta}$. Thus [at least one coordinate step exits](../../ParticleTimeEnergyConvex.lean).

Fix one such direction. [Successive translates](../../ParticleTimeEnergyPacking.lean) by the step of the corresponding part of the shell are disjoint since convexity prevents a return. Restrict the increments to a ball of radius $R=h^{(1-\beta)/(d+1)}$. Packing translates with total shift at most one bounds the volume per direction by $t(R+1)^d$ times the unit ball volume. Inside this ball use the bounded proposal density and outside use $\mathbb E\|G\|/R$. [The result](../../ParticleTimeEnergyShellBound.lean) is $O(w/R)$ uniformly in $x$. This gives $s=2(1-\beta)/(d+1)$.

### An energy for just one coordinate

For any `Model 2` satisfying
$$
 p_\pi(s,z)=c(1+s^2)^{-2}e^{-z^2},\qquad
 V(s,z)=s^2+z^2+F(s^2)
$$
with $c>0$ and $F$ nondecreasing on $[0,\infty)$, use [`meshEnergy_axis M hc hp hF hV`](../../ParticleTimeEnergyMesh.lean). Take $E(s,z)=z^2$. The heavy coordinate costs a factor at most $4(1+\|y-x\|)^4$ in the ratio. The [Gaussian projection](../../ParticleTimeEnergyShellProjection.lean) controls the proposal interval. The energy sublevel alone has infinite area. For a strict improvement over $x$ the new first coordinate satisfies $|s|\le\|x\|$, since otherwise both the squared norm and the added term would be at least their old values. The second coordinate is bounded by $\sqrt{3e^{BN}}$ on the energy sublevel. [This gives the third estimate](../../ParticleTimeEnergyAxis.lean).

Choosing $F(r)=\exp(\exp(r^2))-e$ recovers the [example outside both tail tests](time-volume.md#what-the-tail-tests-miss). Lean proves the implication for every supplied model with these equations. The illustration of failure of the two earlier tests is analytical.

## Why high energy cannot persist on a long surviving run

Write $H_j=\max_i E(X_i(j))$ at the completed event $j$. For measurable $E$ at a positive mesh ratio, the first two estimates imply [`firstHitTime_energy_confined`](../../ParticleTimeEnergyConfine.lean). There is a **single** $B>0$ such that for each fixed $a>0$, eventually
$$
 \Pr\left(K>e^{aN},\ \max_{j\le\lfloor e^{aN}\rfloor} H_j>3e^{BN}\right)
 \le \exp\!\left(-e^N/(2N^2)\right).
$$
The order of the quantifiers lets us choose the region and then the horizon.

**Large increases.** The [initial bound](../../ParticleTimeEnergyInitial.lean) compares the density with its value at zero inside the ball of radius $e^r$ and uses the spatial second moment outside. It gives $\pi\{E>E(0)+(d+2+k)r\}=O(e^{-2r})$. For a birth to increase $H_j$ by more than $u$, some accepted attempt must raise the energy by more than $u/T$. The [Metropolis test](../../ParticleTimeEnergyKernel.lean) bounds the conditional probability by
$$
 TC_0 e^{-u/T},\qquad C_0=\mathbb E[C(1+\|G\|)^k].
$$
The bound holds on any measurable history at event $j$. The Gaussian has the [required moment](../../ParticleTimeEnergyWeight.lean).

**A chance to decrease.** From any surviving history the [two preparation phases](../../ParticleTimeReset.lean) can make the cloud agree at a site of maximum likelihood within $2N$ births at cost $e^{-O(N)}$ in probability. The argument uses [equality of sites at equal recorded likelihoods](../../ParticleTimeEnergyExit.lean) almost surely and the [factorial estimate](time-volume.md#how-the-window-arises). For
$$
 m=\left\lceil N\left(1+\log\frac{1+\delta_N}{\delta_N}\right)\right\rceil
$$
further births at that same location, the strict hit is forced. A first exit from agreement must be a strict record.

Start with $H_j\ge R+w$. If agreement is reached below $R$, the required decrease already holds. Otherwise, for the common energy $h\ge R$, a record of energy at least $h-w$ must either enter $[h-w,h+w]$ or rise by more than $w$. For $R$ sufficiently high and $w\ge Te^N$, [these events cost](../../ParticleTimeEnergyBad.lean) at most $T(1+C_0)e^{-N}$ per birth, using the interval and increase bounds. The total over $m$ steps is eventually at most $1/2$. After a lower record, a [second period of agreement](../../ParticleTimeEnergyReset.lean) can move the whole cloud to that record. Summing over [disjoint first exits](../../ParticleTimeEnergyStep.lean) gives [`time_energy_block`](../../ParticleTimeEnergyBlock.lean). For some $D>0$ a block of $\ell=4N+m+1$ events has conditional probability at least $e^{-DN}$ of stopping or reaching $H_k\le H_j-w$ **at some time within the block**.

**Crossing the interval.** Choose $w=e^{(D+10)N}$ and then $R=e^{BN}\ge w$ large enough for the proposal bound to be at most $e^{-N}$ above $R$. Outside exceptional initial states and jumps exceeding $u=Te^N$, a first crossing of $R+2w$ requires a stay in $(R+w,R+2w]$ through $k$ consecutive blocks where $(k\ell+1)u\le w$. Any successful block breaks that stay. [The adapted crossing estimate](../../ParticleTimeEnergyCross.lean) bounds each possible stay by $\exp(-ke^{-DN})$. [The choice of $k$](../../ParticleTimeEnergyScale.lean) makes this at most $\exp(-e^N)$. A union bound through $\lfloor e^{aN}\rfloor$ finishes the estimate without independence between blocks.

**From energy to moments.** Fix the region for this $B$. The chance all initial labels miss the ball of radius $e^N$ is at most $e^{-N^2}$ eventually. Otherwise confinement keeps all strict records inside the region. [The regional block estimate](../../ParticleTimeEnergyRegion.lean) works for any fixed volume exponent $F$ by increasing $a$. Combining the estimates gives [`firstHitTime_mesh_energy`](../../ParticleTimeEnergyTail.lean), for some $a>0$,
$$
 \Pr(K>e^{aN})\le e^{-N^2}+N\exp(-e^N/(2N^2)).
$$
Multiplication by the squared upper cutoff $\exp(2T\log 2\,N\log N+2CN)$ still gives a vanishing bound. [`mesh_time_transfer_energy`](../../ParticleTimeEnergyTail.lean) now transfers the weak law using the earlier estimates outside the [finite window](time-volume.md#how-the-window-arises).

## The radius criterion for arbitrary priors

No extra hypothesis on the prior or potential enters the following equivalence. Write $R_0=\max_i\|X_i(0)\|$ and let $E_N(a,C)$ denote the [remote record event](time-volume.md#the-remote-record-criterion). For $d\ge4b$ use [`mesh_time_moments_iff_radius M hx hδ hr hρ ht hdim`](../../ParticleTimeEnergyRadiusMesh.lean), and below that dimension use `mesh_time_gaussian_moments_iff_radius M hδ hr hρ ht hlt`. Convergence of the first two moments of $X_N$ is equivalent to
$$
 \forall a,C,\lambda>0,\qquad
 \mathbb E\!\left[X_N^2\,\mathbf 1_{E_N(a,C)}
     \mathbf 1_{\{|X_N|>e^{\lambda N}(1+R_0)\}}\right]\longrightarrow0.
$$
For each fixed $a,C$, any **one** fixed $\lambda>0$ gives an equivalent test. The universal version allows an obstruction at any triple to disprove convergence.

Indeed $E_N(a,C)$ requires $A(X_i(0))>e^N$ for every label, with $A(x)=\operatorname{Leb}\{y:L(y)>L(x)\}$. The second moment removed by the additional indicator is bounded by
$$
 \left(e^{2\lambda}\int (1+\|x\|)^2 \mathbf 1_{\{A(x)>e^N\}}\,d\pi(x)\right)^N.
$$
[The proof](../../ParticleTimeEnergyRadius.lean) uses $(1+R_0)^2\le\prod_i(1+\|X_i(0)\|)^2$ and independence. The integral tends to zero by the spatial second moment and finiteness of every $A(x)$.

The [travel proof](time-travel.md) obtains the needed control relative to $1+R_0$ for arbitrary priors. It applies [the deterministic separation estimate](time-separation.md) to one ancestral line by finding nearby points that are separated from later cuts. A sequence of successive record holders could switch between families. [The Lean proof](../../ParticleTimeModel.lean) combines the probability bound with the radius criterion.
