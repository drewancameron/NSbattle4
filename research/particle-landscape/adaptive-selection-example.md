# Why a consistent adaptive kernel can still bias completed totals

29 December 2026 · [Proof review](extension-review.md) · [Positive Gaussian comparison](../../ParticleAdaptiveComparison.lean#L111)

**Analytical counterexample proposed for formalisation.** Exact balance at every cut, predictable selection before the seed, a common domination bound and even uniform convergence of the kernels at rate $N^{-1/2}$ do not ensure the centred CLT. The missing control concerns how the fitted kernel acts on the same empirical measure that selected it. This example does not involve the Gaussian covariance rule.

## A reversible family

Give $X=(u,c)$ the product of a uniform rank $u\in(0,1)$ and a fair bit $c\in\{0,1\}$. Use $L=1-u/2$, so smaller ranks are better and the posterior mean of $c$ is $1/2$. The bounded signed mark
$$
g(u,c)=L(u)(c-1/2)
$$
has prior mean zero. Its completed total is the posterior numerator minus half the evidence. Use the usual one-slot sampler, fresh order, all $N-1$ survivors, one attempt per newborn and exact exponential differences.

For a Borel set $B\subset(0,1)$ let $F_B$ flip the bit at ranks in $B$ and act as the identity elsewhere. It is a prior-preserving involution, and it preserves rank. For row $N$ propose with
$$
R_{N,B}=(1-N^{-1/2})I+N^{-1/2} F_B .
$$
Apply the ordinary strict destination test at the deleted rank $q$. A tied seed stays put. For every frozen $B$, the move is reversible for the prior and the censored move preserves the prior on every strict cut. The oracle is identity, hence pure copying. The total variation error of the transition at every seed and cut is at most $N^{-1/2}$. For $h\ge0$ a common envelope is $h(u,c)+h(u,1-c)$, with prior integral $2\pi h$.

At birth $k+1$ first delete the victim. Select the ranks strictly below $q$ which occur **exactly once among the survivors and have bit zero**. Call their number $J_k$. Choose $B_k$ containing precisely those ranks amongst all ranks in the survivor sample. This is measurable and is common to all possible choices of the future seed. One can use the selected finite set. To avoid relying on changes on a prior-null set, take the union of open intervals about those ranks of radius one third of their distance to the nearest distinct survivor rank or endpoint, including $q$ among the excluded ranks. There is no fixed bound on the number of intervals.

## A signed drift that survives averaging

Write $\eta_k$ for the live average before the deletion, $\eta_k^-$ for the survivor average, $D$ for the deletion and $Y$ for the birth. Conditional on the history and fresh order, only the selected zero bits can change. Flipping increases $g$ by $L\ge1/2$. Consequently
$$
\frac{J_k}{2\sqrt N(N-1)}\le
 \mathbb E[g(Y)\mid\text{history, order}]-\eta_k^-g
 \le \frac{1}{\sqrt N}.
$$
Almost surely the initial ranks are all distinct. After $k$ events at most $2k$ initial labels have ever been a victim or seed. Every untouched initial zero label still has its original rank all to itself, because births only copy a seed's rank. Removing the next victim costs at most one more such label. Every remaining untouched singleton is strictly better than the victim. Thus
$$
\mathbb E J_k\ge N/2-2k-1 .
$$

Let $Z_k=Z_k^N(g)$, $v_k=e^{-k/N}$ and $w=v_{k+1}$. Subtract consecutive completed totals to get the exact [marked increment](totals.md)
$$
Z_{k+1}-Z_k=
 \frac{w}{N}(g(Y)-\eta_k g)
 +(v_k-w-w/N)(g(D)-\eta_k g).
$$
Here $|\eta_k^-g-\eta_k g|\le1/(N-1)$ and $v_k-w-w/N=w(e^{1/N}-1-1/N)=O(N^{-2})$. Summing the expected increments through $k=\lfloor N/8\rfloor-1$, using $\mathbb E Z_0=0$ and the lower bound on $\mathbb E J_k$, yields
$$
\liminf_{N\to\infty}\sqrt N\,\mathbb E Z_{\lfloor N/8\rfloor}
\ \ge\ \frac{1-e^{-1/8}}{8}>0 .
$$

The scaled variables are uniformly integrable. The initial average has bounded scaled second moment. The drift per step is bounded in absolute value by $O(N^{-3/2})$ and the martingale differences by $O(1/N)$. Orthogonality therefore bounds the scaled second moment over this fixed horizon. A centred Gaussian weak limit would force the means to converge to zero. The same drift argument without flips gives vanishing scaled bias for the oracle.

For the posterior ratio the denominator is always in $[1/2,1]$. The evidence uses only ranks and is pathwise identical to that of a pure-copy run using the same seeds and orders. Its deterministic-horizon limit is $\pi L=3/4$ by the [fixed-score result](../../ParticleRandomRankEvidence.lean). A centred Gaussian posterior CLT would imply a centred Gaussian limit for the signed total by multiplication, which is impossible.

## A second check by coupling

Run the fit and pure copying with the same initial cloud, label priorities and seed indices. All ranks agree forever, so the evidence trajectories agree exactly. On each label the fitted bit is always at least the copied bit. A flip can only increase a zero, and a copy preserves the ordering. Dead and live differences of $g$ are therefore nonnegative.

Put $K=\lfloor N/8\rfloor$. Protect the best $\lfloor 3N/4\rfloor$ initial ranks. Every label at any of these ranks survives through $K$, including newborns, since there must still be an initial label with a worse rank at each deletion. The number of protected initial zeros is $(3/8+o_{\Pr}(1))N$. At most $K$ of them have been selected as a seed by any of these times. Each untouched one is still a strict singleton. Thus for any $c<1/4$, with probability tending to one over the initial cloud, each birth has conditional probability at least $c/\sqrt N$ of flipping an untouched protected zero.

Let $F_K$ count these flips. Their conditional probabilities are at most $1/\sqrt N$, so the variance of the sum of the martingale differences of the indicators is at most $K/\sqrt N$. Dividing by $\sqrt N$ makes this sum vanish in probability. For every $a<1/32$, $\Pr(F_K\ge a\sqrt N)\to1$. Each counted newborn survives with a unit bit difference and contributes at least $1/2$ to the live sum difference. Hence
$$
\sqrt N(Z_K^{\rm fit}-Z_K^{\rm copy})
\ge \frac{e^{-K/N}F_K}{2\sqrt N}.
$$
For every $b<e^{-1/8}/64$, the left side exceeds $b$ with probability tending to one. The paired posterior difference has the same lower bound since the shared evidence is at most one. This proves separation from the oracle law directly. The [finite checks](check_extension_review.py) enumerate the rank protection and sign argument on small histories, including ties.

## Consequence for a general theorem

The example even leaves the evidence trajectory unchanged. A check on that trajectory alone would miss the posterior error. The selector fits the signs of the empirical marks using an increasingly rich family of kernels. A fixed list of bounded summaries, suitable control of the class of composed tests, or an independently proved small accumulated prediction error is essential to the proposed proof route. Mere convergence in operator norm does not supply that estimate at this rate. Uniform $o(N^{-1/2})$ error would rule out this particular mechanism directly.
