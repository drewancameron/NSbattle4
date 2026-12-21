# Two tagged families and an independent branching comparison

[Research map](README.md) · [G1 and the direct pair recursion](genealogy.md) · [Split times](pairs.md) · [Lean handoff](next-session.md)

**Proposed theorem F1.** Any fixed number of initial families, with all their actual births over $[0,H]$, should admit a coupling to independent **discrete** branching families in which the full trees of birth times, parent indices and positions agree with probability tending to one. This is a triangular comparison. Both processes depend on $N$. Death times are excluded. They need not agree exactly. A benefit is a direct route to G1 via one- and two-family expectations. No convergence of a process in a space of continuous-time trees is needed.

**Lean status.** [The fixed-rank bound](../../ParticleStrip.lean) counts at most $1+2N\eta/r_H$ strip visits. It integrates against every finite proposal measure and gives a summed transition-operator bound at one fixed seed. [All cumulative family moments](../../ParticleFamilyMoments.lean) hold under the original laws. The coupling of birth histories in F1 remains open.

## What to borrow from branching and ensemble theory

[Harris & Roberts (2017), §4.2](https://doi.org/10.1214/15-AIHP714), [text](https://purehost.bath.ac.uk/ws/portalfiles/portal/135741199/AIHP1409_004R1A0.pdf#page=7) organise pair moments by the time two marked lines split. [Harris, Horton, Kyprianou & Powell (2024)](https://doi.org/10.1214/24-EJP1098), [author text, Lemma 6 and introduction](https://arxiv.org/pdf/2211.08662) allow nonlocal offspring and different observation times. A parent can stay and its child can move. That is the relevant branching pattern here. In NS a global extremum determines eligibility and one slot is updated. Independent branching needs a comparison theorem. The long-survival conditioning in the latter paper is a separate regime.

[Aristoff & Zuckerman (2020)](https://doi.org/10.1137/18M1212100), [Theorem 3.3 and Lemma 3.4 in the author text](https://arxiv.org/pdf/1806.00860#page=7), split a finite-particle weighted-ensemble variance into initial, mutation and selection contributions by conditioning twice. A useful check here is to include the variance of the random parent choice even when the move is deterministic. In the auxiliary tree the local variance contains both a Bernoulli reproduction term and the variance conditional on reproduction. Together they give the raw second moment below up to an order-$p^2$ term.

## A reference process with an exact mean law

Use [the scheduled row and assumptions of G1](genealogy.md). Write $s_j=j/N$, $J=\lfloor NH\rfloor$, $p=1/(N-1)$, $C_j=1_{\{z<r_{s_j}\}}$ and $P_j$ for the scheduled transition at the **deterministic** mass $r_{s_j}$. Start a reference family with one draw from $\pi$. Keep every historical occurrence. During step $j\to j+1$ each occurrence with $C_j=1$ independently has one child with probability $p$. Given a birth from $x$ draw its position from $P_j(x,dy)$. All occurrences remain in the historical list. The children start reproducing at the next step. Record the event index and parent for every birth. Different roots use independent randomness.

Let $\nu_j$ be the expected counting measure of one historical family. There is an exact recursion
$$
 \nu_{j+1}=\nu_j+p(\nu_j C_j)P_j,\qquad
 \nu_j C_j=(1+p)^j \pi C_j.
$$
The second identity follows by induction using nested cuts and invariance at the current cut. Hence the expected number of children in step $j$ is $p(1+p)^j r_{s_j}=1/N+O_H(N^{-2})$, each with mean law $\mu_{s_j}$ after normalisation. The expected cumulative count and every fixed moment are bounded uniformly through $J$. For the higher moments condition on a family size $D$. Its increase $Z$ satisfies $0\le Z\le D$ and $\mathbb E[Z\mid\mathrm{past}]\le pD$. Use $(D+Z)^m-D^m\le(2^m-1)D^{m-1}Z$. The same bound works for the actual tagged family.

## The coupling to prove

Pick any fixed $a$ distinct initial labels for all large $N$. Share their iid starting positions. Compare the list of *historical occurrences*, in order of birth, retaining their individual identities even at repeated positions. A live physical slot points to one historical occurrence until deletion. The proposed bound is uniform over the choice of labels. First stop the comparison at a discrepancy or if the total number of tagged occurrences exceeds $L$.

1. **The parent law.** Reveal the fresh physical order. A tagged occurrence in the survivor pool is the seed with probability $p$. At most one tagged occurrence is selected. The reference has independent Bernoulli indicators for eligible tagged occurrences. For identical eligible lists of size $m\le L$ the discrepancy probability is at most $O(m^2 p^2)$, by expanding the no-birth and singleton probabilities and bounding the probability of multiple births. For unequal lists add $p$ times the size of their symmetric difference. Couple these finite choices conditionally, then on a non-tagged physical choice sample uniformly among the remaining eligible physical seeds. Use shared fresh attempt noise on a matched birth, independent noises for unmatched births. Check both marginal laws given the enlarged past. The reference transition must remain the product transition even after conditioning on the physical history.
2. **Eligibility.** Fix $0<\eta<1$. Pay once for the event $\max_{j<J}|q_j-r_{s_j}|>\eta$ using [`S.scaledCurrentCutoff_moments_order`](../../RefreshCutoffMoments.lean). Before the first such violation, a historical occurrence of rank $z$ on which eligibility differs has $|z-r_{s_j}|\le\eta$. Every old deletion has rank at least $q_j$, and the current victim has rank exactly $q_j$. Every strict interior occurrence is a survivor. Each fixed rank lies in this strip for at most $2e^H N\eta+2$ grid indices. Summing the conditional discrepancy costs up to the stopping index gives $O_H(L(\eta+1/N))$. This argument includes exact boundary ties.
3. **Destination checks.** The first discrepancy of coupled walks requires a proposed mass in $[r_{s_j}-\eta,r_{s_j}+\eta]$. For a fixed parent $x$ dominate the distribution of every possible intermediate point by the ordered product of positive operators $I+R_i$ for the preceding *uncut* proposal factors. At attempt $i$ integrate the strip indicator after $R_i$. The resulting finite measure depends on $x$ and $i$, independently of the time grid. Its mass is at most $2^{i-1}$ with attempts numbered from one. Sum over $j$ **inside** this integral using the same strip count. Multiply by the probability at most $p$ of a matched birth from this occurrence. Summing over at most $L$ occurrences costs $O_{H,T}(L(\eta+1/N))$. This avoids continuity assumptions on the kernels. See the [scheduled strip and envelope argument](../../RefreshEnvelope.lean).
4. **Remove the stops.** Use the moment estimates for the family-size exit and the cutoff estimate for the first mass violation. The proposed total failure bound for each fixed positive integer $m$ and large $N$ is
$$
 C_{a,H,T,m,M,S}\left[L^{-m}+(\sqrt N\,\eta)^{-m}
       + L^2/N + L(\eta+1/N)\right].
$$
   For example use $L=\lceil N^{1/12}\rceil$ and $\eta=N^{-1/3}$. Bound discrepancies up to the first violation using predictable indicators. Conditioning the one-step estimates on a *future* good event would lose the specified parent probabilities.

**Lean alternative.** For a first proof avoid constructing an infinite joint coupling. Test against any bounded measurable functional of the historical tagged lists at step $J$. Propagate it backwards with the reference kernel. At each physical step subtract that one-step conditional expectation on the same current lists. Bound the difference in expectations by the sum of the three discrepancy estimates above using finite parent probabilities and a common draw for a singleton. This telescoping calculation would prove a total variation bound directly. The reference lists can be recursive sums or finite lists, with a deterministic bound $a2^J$ on their length. Avoid a state space of functions on uncountably many points.

## From the trees to G1

**First moments of a terminal test.** At $k=\lfloor Nt\rfloor$ evaluate the historical list on the strict terminal test $C_t f=1_{\{z<e^{-t}\}}f$. Work backwards with
$$
 w_k^N=C_t f,\qquad w_j^N=w_{j+1}^N+p C_jP_jw_{j+1}^N\quad(j<k).
$$
The sum of $w_j^N$ over the historical family is a martingale. The deterministic target is the supported response $w_s$ in [G1, step 2](genealogy.md#proof-of-g1-by-a-family-record-recursion). Seek $\max_{j\le k}\|w_j^N-w_{s_j}\|_\infty=O_{H,T,f}(1/N)$ even for Borel $f$. For each **fixed** $x$, sum the absolute one-cell integration defects over time before taking the supremum over $x$. The lower-time equation gives a uniform Lipschitz bound for $w_s$. A cut of $x$ changes in at most one cell. For a proposal, integrate against the time-independent envelopes from step 3 and observe that each proposed rank crosses at most one grid interval, allowing two with endpoint conventions. This gives the same order after integration. The final fractional cell and $p-1/N$ cost $O_H(1/N)$ in total. For the error recursion, sum its signed increments from $j$ to $k$ at fixed $x$, then use the accumulated defect bound and discrete Gronwall on $p\sum_{i=j}^{k-1}\|w_{i+1}^N-w_{s_{i+1}}\|_\infty$. Summing per-cell suprema of the defects would fail already for the identity kernel.

**Second moments without differentiating a covariance.** Use two such martingales, stopped at their own terminal indices. In a cell common to both, the conditional covariance contributed by an eligible occurrence $x$ is
$$
 p P_j(w^1_{j+1}w^2_{j+1})(x)
   -p^2 P_jw^1_{j+1}(x)\,P_jw^2_{j+1}(x),
$$
where both $w^i$ are discrete. Distinct occurrences have conditionally independent children. Sum using the exact $\nu_j C_j$ and constrained invariance. The second term costs $O_H(1/N)$ over all cells. With the first-moment comparison, the initial raw product plus the bracket tends to
$$
 \pi(w^1_0 w^2_0)+\int_0^{t_1\wedge t_2}\mu_s(w_s^1w_s^2)\,ds
$$
in continuous-time notation. This is exactly the raw limit in G1.

**Return to physical averages.** Use the one-tag comparison to identify the expectation of a family product and the two-tag comparison to show that distinct family products have covariance tending to zero. Truncate products first and use higher family moments. Averaging over initial labels then gives an $L^2$ limit. Apply G1's historical-to-live estimate and finite-mesh argument. No permutation-invariance theorem for the physical array is needed if the comparison bound is uniform in the initial indices. The same birth-tree comparison could handle signed totals, but controlling deletion times and the survivor-mean controls of [G3](inference.md) requires additional work.

**Why try this before a general tree theorem?** The reference process is explicit and its strict-cut mean identity is exact. The main technical bet is the summed strip estimate with a fixed historical parent. First formalise that deterministic estimate and the one-family bracket. If list-valued kernels become the bottleneck, [the direct weighted pair argument](genealogy.md) avoids those kernels while targeting the same covariance.
