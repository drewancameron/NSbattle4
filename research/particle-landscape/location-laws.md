# Fitted location walks with independent disc draws

29 December 2026 · [Public calls](CheckExtensions.lean#L4237) · [Acceptance proofs](LocationTargets.lean) · [Proof plan](../../PROOF_PLAN.md) · [Recheck](next-session.md#recheck-from-the-project-root)

A survivor covariance can change the displacement distribution itself. On any fixed measurable restriction of the uniform square with positive area, the [direct sampling theorems](../../ParticleLocationSampling.lean) give a unique crossing and stopped inference for two orientations of a fitted ellipse. The sampler needs only the initial points, deletion orders, parent choices, independent uniform disc draws and, for score atoms, uniforms to resolve ties.

The fit changes relative step lengths. At $N=3$ with two distinct survivors the aligned proposal preserves displacements along the line joining them and contracts perpendicular displacements. The inverse proposal exchanges these roles. Both give marginal limit laws for bounded reports. The [finite-population obstruction](#the-first-birth-after-two-attempts) below concerns the inverse orientation.

## Sampling rule

Let $\pi_0$ be uniform on $(0,1)^2$, $s=\pi_0(A)>0$ and $\pi=\pi_0(\cdot\mid A)$. The region may be disconnected. All ranks, population moments and reporting centres use this conditional prior. The likelihood $L$ is bounded, measurable, nonnegative and strictly positive on a set of positive conditional mass.

1. At event $k+1$ use a fresh uniform order to remove one of the $N=n+2$ labels at maximal rank. Keep every other label, including ties. Fit the covariance $C$ of a fixed pair of square-integrable features on the $N-1$ survivors with divisor $N-1$. The physical axes are one choice.
2. Set $B=I+C/(\tau+\operatorname{tr}C)$ for fixed $\tau>0$. The raw fit uses $\tau=0$ and $B=I$ at zero trace. Freeze the matrix before choosing a uniformly random surviving label as parent.
3. From the current point $x$ propose $x+S Z$ for $Z$ uniform on the open disc of radius $1/2$. The orientation fixes $S$ as in the table. Test the destination against $A\cap(0,1)^2$ and the strict rank cut $z_{\rm new}<z_{\rm victim}$. Any failure holds the old state.
4. Make exactly $T=m>0$ attempts with independent noise, using the same matrix and cut. The final state fills the deleted slot. [One complete event](../../ParticleLocationEvent.lean)

| Orientation | Linear map $S$ | Along the difference of two survivors | Perpendicular to it |
|---|---|---|---|
| `.aligned` | $B/\det B$ | $1$ | $1/k$ |
| `.inverse` | $B^{-1}$ | $1/k$ | $1$ |

The last two columns assume $N=3$ with one copy of each of two distinct physical points after deletion. They give multipliers before either rejection test. Two locations with unequal multiplicities can have a different covariance. For squared distance $a>0$, $k=1+a/(4\tau+a)$ and the raw value is $2$. For a general covariance eigenvalue $\lambda$, [the aligned multiplier](../../ParticleLocationAxes.lean) is $(1+\lambda/(\tau+\operatorname{tr}C))/\det B$ at positive ridge. This bounded adjustment preserves the ordering of the axes. Its displacement covariance is proportional to $B^2/(\det B)^2$. The overall scale is set by the disc. The ratio of long to short axes is at most two for valid fits. Scaling by a covariance square root would require separate bounds. [Three-label calculation](LocationTargets.lean#L200)

The direct call `sample_band` uses the atomless ridge score, with $z(x)=\pi\{L>L(x)\}$. For other scores, `sample_score` allows both atomless laws and atoms, including a zero plateau. Carry $v$ as part of the state and use
$$
z(x,v)=\pi\{L>L(x)\}+v\,\pi\{L=L(x)\}.
$$
The initial tie coordinates are independent uniforms. Each proposed pair gets a fresh independent coordinate, even if the proposed physical point equals the old one. [Support rejection](../../ParticleLocationCarried.lean) and [strict rank rejection](../../ParticleLocationWalk.lean) both keep the entire old pair. The physical features and marks ignore the coordinate in `sample_score`. This uses the full conditional prior, including its zero-score mass. It does not settle the unchanged sampler that compares raw likelihood ties.

## Public calls

Import `ParticleExtensions` and open `NestedSampling ParticleReview MeasureTheory ProbabilityTheory`. The following extractions use `hA : MeasurableSet A`, `ha : 0 < CurvedRidge.prior.real A`, `hm : 0 < m`, `hδ : 0 < δ`. The score call also needs measurability, nonnegativity, a bound and positive conditional mass above zero. The [examples](CheckExtensions.lean#L4301) supply complete statements.

~~~lean
obtain ⟨t,ht,stop,fits⟩ := (Location.sample_band .aligned hA ha hm).1 hδ
obtain ⟨bx,by'⟩ := Hard.truncated_coordinates hA ha
obtain ⟨raw,reg⟩ := fits measurable_fst measurable_snd bx by' hu bu
obtain ⟨V,W,hV,hW,both⟩ := reg hτ
~~~

Here `hu` and `bu` give a measurable bounded mark and `hτ` is the positive ridge. Apply `both` to the fitted selector with `.inl rfl` or its population clock with `.inr rfl`. The first component covers the uncapped report and the second accepts a deterministic deadline sequence with the margin below.

~~~lean
obtain ⟨t,ht,stop,fits⟩ :=
  Location.sample_score .inverse hA ha hL h0 hb hpos hm hδ
obtain ⟨raw,reg⟩ := fits hx hy bx by' hu bu
~~~

Here `hx hy bx by'` supply any fixed pair of measurable physical features in $L^2(\pi)$. Both orientations work in both calls. [Flat likelihood with a raw fit](CheckExtensions.lean#L4320)

For the curved ridge $L(x,y)=1+\exp(-64|y-x^2|)$, `(Location.sample_band o hA ha hm).2 w hw hu` chooses a tolerance for the band $B_w=\{|y-x^2|<w\}$ whenever $0<\pi(B_w)<1$. It gives the exact crossing $t=-\log\pi(B_w)$ and the strict cut agrees with $B_w$ almost surely. [Conditioning on $B_{1/4}$](CheckExtensions.lean#L4279) gives [the mass bound](../../ParticleLocationBand.lean#L101) $1/64\le\pi(B_{1/128})\le1/16$. The tolerance may depend on the band. The fit and the mark are chosen after the crossing.

## What the reports give

Let $r_j=e^{-j/N}$ and $D_j(u)=\sum_{\ell=1}^j(r_{\ell-1}-r_\ell)u(X_\ell^{\rm dead})$. The completed total is $Y_j(u)=D_j(u)+r_j\bar u_j$ using the post-replacement live mean. The first $J\ge1$ with $r_J\bar L_J<\delta D_J(L)$ stops the run. Equality continues it. Zero records a miss and reports the initial mean. The deadline version uses the final completed index on a miss. [Miss convention](../../ParticleLocationRead.lean#L42) · [Deadline search](../../ParticleLocationRead.lean#L47)

For each fixed $\delta>0$ the positive crossing solves
$$
(1+\delta)\int_{\{z<e^{-t}\}} L\,d\pi=\delta\,\pi L.
$$
Integrate over the augmented law when carrying ties. [`DirectStop`](../../ParticleLocationStops.lean#L41) gives the signs on either side, uniqueness for nonnegative times, measurability of $J$, vanishing miss probability and $J/N\to t$ in probability for every fixed measurable selector in this family. [`History.first`](../../ParticleLocationStops.lean#L18) identifies the strict hit on every history, including null histories. Success on every possible stream is a stronger property.

For each fixed pair of fitting features the reference uses population moments at the cut at time $k/N$. Each rule uses its own stopping index. [`DirectReports`](../../ParticleLocationHistory.lean) covers $Y_J(u)$ with centre $\pi u$ and $Y_J(Lu)/Y_J(L)$ with centre $\pi(Lu)/\pi L$. A zero denominator gives zero. Take $u=L$ in the total for evidence. For each report $R$ with centre $c$ one $V\ge0$ gives
$$
\sqrt N(R-c)\Rightarrow\mathcal N(0,V),\qquad
\sqrt N(\mathbb E R-c)\to0,\qquad N\operatorname{Var}(R)\to V.
$$
This variance works for the fit, its reference and deadlines $\lfloor N b_n\rfloor$ with $b_n$ eventually above $t$ by a fixed positive margin. It can change with orientation, feature pair, ridge and mark. These marginal laws give no joint coupling estimate or fitted standard error. Unbounded reports, shrinking tolerances, varying ridges and stopping-time fluctuations remain separate.

## Why the direct implementation works

**Normalisation.** On the full shape cube the diagonal entries of $B$ are $1+p_0,1+p_1$ and the off-diagonal entry is $p_2-1/2$. Thus $3/4\le\det B\le4$. Valid covariance fits satisfy $\det B\ge1$. The [adjugate reindexing](../../ParticleLocationAligned.lean) swaps the first two parameters and replaces the third by $1-p_2$, preserving distances and determinant. Let $D$ be the area of the disc. The [moving density](../../ParticleLocationMove.lean) relative to $\pi$ is
$$
w_p(x,y)=s\frac{\det B}{D}\,\mathbf1_{\{\|S^{-1}(y-x)\|^2<1/4\}}.
$$
Every seed has the remaining mass at $x$, including seeds outside the allowed region. Symmetry gives [reversibility](../../ParticleLocationBalance.lean). There is no new normalising factor at the boundary. On the full square every seed in the closed square admits an open set of prior mass $1/64$ excluding that seed where the density is at least $64/63$ for every valid fit. Thus one screened prior redraw cannot realise the attempt. [Pointwise density and strict mass inequality](../../ParticleLocationDensity.lean#L115)

**Uniform control.** For the inverse orientation write $b_p(d)=\|B_p d\|^2$. Changes of membership require $d\in[-1,1]^2$. The [level bound](../../ParticleLocationBounds.lean) is $20\|p-q\|_\infty$ there, so the switch lies in $|4b_p-1|\le80\|p-q\|_\infty$. The [shell](../../ParticleLocationShell.lean) costs at most $640\|p-q\|_\infty$ in square mass. The determinant costs another $5\|p-q\|_\infty$ in the numerator. The factor $s$ cancels the inverse area from conditioning. Both orientations satisfy
$$
0\le w_p\le4/D,\qquad
\sup_x\int |w_p(x,y)-w_q(x,y)|\,\pi(dy)\le (2565/D)\|p-q\|_\infty.
$$
These [constants](../../ParticleLocationVariation.lean) are independent of $A$. The inference result still concerns a fixed region.

**General density family.** [`Location.Family`](../../ParticleLocationDefs.lean) assumes joint measurability, symmetry, nonnegativity, row mass at most one, a uniform bound $B_0$ and a uniform integrated variation constant $L_0$. Centre the test at the seed to absorb the holding atom. A signed unit test costs $2L_0$ per unit distance. For $[0,1]$ tests at a common strict cut, the [product bound](../../ParticleLocationProduct.lean) is $1-(1-e)^T$ with $e=\min(1,L_0\|p-q\|_\infty)$. The [positive envelope](../../ParticleLocationEnvelope.lean) adds at most $T B_0$ times the prior mean. A cubic grid and survivor tracking give the [reference comparison](../../ParticleLocationInference.lean). For a joint stable lift with a Lipschitz family and a stopped comparison, [`matrix_product_stopped`](../../ParticleLocationStopped.lean#L56) gives convergence of the next product at $J+1$ for the positive ridge, in outer probability uniformly over common cutoffs, seeds and measurable unit-interval rewards. [The public test](LocationTargets.lean#L87) uses the native full-square ridge run with the physical axes. No next-shape limit at a raw discontinuity is required.

**From the proof simulator to the sampled run.** A [joint measurable draw](../../ParticleLocationTicket.lean) picks a tagged moving point or a hold. The [projection](../../ParticleLocationSequence.lean) holds at every auxiliary seed, while the rank identity is almost sure on one stable set. The [walk law](../../ParticleLocationWalk.lean) matches the final state at every frozen shape, seed and cut. The [event law](../../ParticleLocationEvent.lean) includes the order and parent choice. Equality of all finite prefixes gives the [infinite history law](../../ParticleLocationPath.lean), even with different noise spaces. The [transfer](../../ParticleLocationTransfer.lean) applies a common measurable readout. This identifies the law of the entire labelled record, without matching random seeds or internal attempt diagnostics.

## The first birth after two attempts

Fix the full square, ridge score, physical axes, positive ridge, inverse orientation, $N=3$ and $T=2$. Prescribe a countable collection of finite menus of kernels. [`Location.observed_all_parents K hτ`](../../ParticleLocationObserved.lean) gives one measurable set of initial clouds with probability at least $2^{-18}=1/262144$. For **every** cloud in it, every order deletes label zero and **either** surviving parent gives the obstruction. Condition on the cloud, order and chosen parent. For every menu and every nonnegative weighting there is a measurable set inside the realised strict cut and the $3/8$ band, excluding the parent, where the conditional birth law and the weighted menu disagree about positive mass. The weights may depend on all the revealed variables. The test set may depend on the weights.

Specifically, [`Hard.DiffersAt`](../../ParticleHardBirth.lean) compares the birth distribution at parent $x$ with $\sum_j a_j K_j(x,\cdot)$. Each $K_j$ is a **fixed kernel of the parent alone**. Only the weights $a_j$ can use the other revealed variables. A menu of complete schedules that each run a new walk at the realised strict cut can produce cut-dependent kernels. The obstruction leaves such schedules open.

For a fixed parent $x\in(0,1/16)^2$ and other survivor $y$, put $d=x-y$, $a=\|d\|^2$. The [diagonal level](../../ParticleLocationPair.lean) is
$$
2+(d_1+d_2)^2(8\tau+3a)/(4\tau+a)^2.
$$
It avoids every countable set almost surely over $y$. Distinct levels admit a [diagonal test](../../ParticleLocationRay.lean) at a displacement whose two levels straddle one. At the smaller level, two half-displacements have level below $1/4$ and the walk can reach an open target through a neighbourhood of the midpoint. At the larger level even two accepted displacements cannot reach it. Holding moves also obey this bound. For a fixed parent and cut a menu of size $j$ can match at most $2^j$ levels, one per [active subset](../../ParticleLocationPatterns.lean).

The victim has rank at least $r(\mathrm{bandTime}(3/8))$ with probability at least $1/4$. Each other label lies in the small square with probability $1/256$. Removing null sets for [both possible parents](../../ParticleLocationBoth.lean) and all discrete choices preserves the mass bound. The pointwise conclusion uses Lean's chosen conditional kernel. Another version can require removing another null set of clouds. This argument leaves open averaging over the parent, countably infinite mixtures, menu entries themselves chosen from the realised cutoff, other orientations or walk lengths, and mode loss.
