# Genuinely unbounded likelihood-weighted marks

[Public contracts](WeightedTargets.lean) · [Examples](CheckExtensions.lean#L5218) · [Product sampler](intrinsic-laws.md) · [Exact checks](check_weighted.py)

On the increasing-score Lomax product, the original completed numerator and posterior average have marginal Gaussian limits for
$$
 L=1-\frac1{1+x},\qquad u=x^\gamma g(y),\qquad 0<\gamma<\tfrac12,\qquad |g|\le 1 .
$$
Here $x$ has the Lomax law $\Pr(x>b)=1/(1+b)$ for $b\ge0$ and $y\sim\nu$ is an independent standard Borel coordinate under the prior $\pi$. The auxiliary factor $g$ is measurable. Choose any fixed number $m>0$ of attempts and any fixed tolerance $\delta>0$. The [same lift](WeightedTargets.lean) works before choosing the tolerance, exponent and factor. Write $A=\pi(Lu)$ and $Z=\pi L=1/2$. At the first strict hit $J$ the [report theorem](../../ParticleWeightedReports.lean) gives
$$
 \sqrt N\big(T_J(Lu)-A\big)\Rightarrow\mathcal N(0,V),\qquad
 \sqrt N\left(\frac{T_J(Lu)}{T_J(L)}-2A\right)\Rightarrow\mathcal N(0,W).
$$
At each event remove one maximum rank, breaking ties by the fresh order. The fitted rule sets the refresh probability to the mean survivor rank before drawing a uniform parent. Its reference uses $e^{-j/N}/2$ after $j$ replacements. Write $X_i^-$ for the deletion at event $i$ and $X_{j,l}$ for live label $l$ after event $j$. The completed total is
$$
 T_j(F)=\sum_{i=1}^j(e^{-(i-1)/N}-e^{-i/N})F(X_i^-)
       +\frac{e^{-j/N}}N\sum_{l=1}^N F(X_{j,l}).
$$
The search first tests $j=1$ and stops when the second term for $L$ is strictly less than $\delta$ times the first. Each rule uses its own history and index. A miss returns index zero and the ratio uses zero at a zero denominator. A finite search forces its last completed index on a miss. The same $V,W\ge 0$ work for both searches, the fitted rule and its reference, and more generally every selector tracking that reference. A finite deadline must eventually exceed the crossing time by a fixed positive margin. There is no upper bound on its growth.

## What is unbounded

The [rank](../../ParticleIntrinsicRank.lean) $z=1/(1+x)$ is uniform. For $g=1$, $Lu$ grows as $x^\gamma$ in the tail. For every real $c$, both $Lu$ and $L(u-c)$ exceed every finite threshold on a set of positive prior mass. The [second moment of the numerator](../../ParticleWeightedPower.lean) and [that of the contrast](../../ParticleWeightedPowerContrast.lean) are finite exactly when $\gamma<1/2$ among positive powers. Indeed $x\le 1/z$, and for $x\ge1$ we have $L\ge 1/2$. For $2\gamma\ge1$, $x\le 1+4(Lx^\gamma)^2$ contradicts the infinite prior mean if the square is integrable. Subtracting $cL$ preserves square integrability in either direction. This threshold concerns the prior second moment. The theorem makes no claim of a sharp threshold for Gaussian convergence.

An [auxiliary sign](../../ParticleWeightedPowerSigns.lean) takes $+1$ on a valid cylinder of independent fair signs and $-1$ elsewhere. If it specifies $s$ coordinates, the weighted centre is $\pi(Lx^\gamma)(2^{1-s}-1)$. Every nonempty pattern has positive mass in both weighted tails. With one bit both centres are exactly zero. This case uses the coordinate whose refresh probability changes with the fitted survivor ranks.

## Why the truncation is centred inside the cut

Write $\mu$ for the radial prior. Fix $H\ge0$ and put $c=e^{-H}/4$, $A_c=\{z<c\}$. Consider a general radial $f\in L^2(\mu)$, measurable and pointwise bounded outside $A_c$. For the weighted power take $f=Lx^\gamma$. For integer $b$ use the [centred residual](../../ParticleWeightedTrim.lean)
$$
 d_b=f\,1_{A_c\cap\{|f|>b\}},\qquad
 h_b=d_b-\frac{\mu d_b}{\mu(A_c)}1_{A_c},\qquad v_b=(f-h_b)g .
$$
Then $v_b$ is bounded and $\pi v_b=\pi(fg)$ exactly. The residual $h_b$ vanishes wherever $z\ge c$, has zero radial mean and tends to zero pointwise and in $L^2(\mu)$. A constant correction over the whole space would affect the deleted marks. Leaving the residual uncentred would introduce a factor $\sqrt N$ on its mean.

[The approximation theorem](../../ParticleWeightedApprox.lean) gives one sequence $v_b$ before the selector is chosen. For each fixed selector, every $\epsilon>0$ and $N=n+2$,
$$
 \lim_{b\to\infty}\ \sup_{n\ge0}
 \Pr\left(\max_{0\le j\le\lfloor NH\rfloor}
    \sqrt N\,|T_j(fg-v_b)|\ge\epsilon\right)=0. \tag{1}
$$
Since the prior means agree, (1) is also the difference of the two centred processes. The proof works on the original labelled noise throughout. No independence between the index and the reports is needed. [Addition and scaling](../../ParticleWeightedClass.lean) allow finite sums, arbitrary bounded auxiliary factors by rescaling, and bounded measurable additions.

## One birth and the maximum over the path

Let $h=h_b$, $I=\mu(h^2)$, $F=hg$. On a cloud $X$ set $S=\sum_i F(X_i)$ and $Q=\sum_i F(X_i)^2$. Condition on $X$ and the fresh order for event $j+1$. The victim has maximum rank $a$. On $a\ge c$ its mark is zero. Each attempt draws a fresh radial proposal and either retains the current auxiliary coordinate or refreshes it independently. The selector is fixed before the uniform parent draw. Both branches accept exactly at rank $<a$.

The accepted part has radial integral zero since the strict cut contains the support of $h$. The rejected part transmits the current mark with probability $1-a$. [Iterating the walk](../../ParticleWeightedBirthWalk.lean) and [averaging every survivor slot](../../ParticleWeightedBirth.lean), the final birth mark $B$ satisfies
$$
 \mathbb E[B\mid X,o]=(1-a)^m\frac S{N-1},\qquad
 \mathbb E[B^2\mid X,o]\le\frac Q{N-1}+mI. \tag{2}
$$
Each attempt contributes at most $I$ from its fresh proposal. Tied survivors and copies keep separate votes. The second estimate needs no bound on the seed's mark.

Define $E=S^2+Q+NmI$. At a good cut the change of $E$ is $2SB+2B^2$. Thus the [conditional energy estimate](../../ParticleWeightedEnergy.lean) and [iid initial calculation](../../ParticleWeightedInitial.lean) give
$$
 \mathbb E[E_{j+1}\mid X,o]\le(1+2/(N-1))E_j,\qquad
 \mathbb E E_0=2N\pi(F^2)+NmI\le N(2+m)I .
$$
Freeze the cloud on exit or on reaching $N\epsilon^2$. [Independence of the fresh block](../../ParticleWeightedHistory.lean) and [the maximal inequality](../../ParticleWeightedMax.lean) bound a crossing up to exit. The growth factor through $\lfloor NH\rfloor$ steps is at most $e^{4H}$. While every earlier cut is good the exact dead sum is zero. The completed total is therefore $e^{-j/N} S_j/N$, including $j=0$, and a root-scale error at least $\epsilon$ forces an energy crossing.

Let $D_{n,H}$ be the event that some cloud through $\lfloor NH\rfloor$ has a possible deletion rank below $c$. The [finite-row estimate](../../ParticleWeightedBound.lean) is
$$
 \Pr\left(\max_{0\le j\le\lfloor NH\rfloor}\sqrt N\,|T_j(F)|\ge\epsilon\right)
 \le \Pr(D_{n,H})+\frac{e^{4H}(2+m)I}{\epsilon^2}. \tag{3}
$$
[The survivor rank mean](../../ParticleWeightedFloor.lean) tracks $e^{-j/N}/2$ uniformly in probability and cannot exceed the maximum rank under any order. Thus the first term tends to zero independently of $b$. For a given probability budget, choose the population threshold first. Above it use (3). On the finitely many smaller rows, [pointwise convergence](../../ParticleWeightedFixed.lean) suffices because each finite prefix uses finitely many mark evaluations. This gives the full supremum in (1).

## Passing to the reports

Choose $H>t_\delta$. Consistency of the [first strict index](../../ParticleWeightedTotal.lean) removes the event $J>\lfloor NH\rfloor$. Each fixed bounded $v_b$ has a common Gaussian limit across the tracking selectors. [The convergence argument](../../ParticleWeightedLimit.lean) compares characteristic functions using (1). At a sufficiently small nonzero frequency the limiting modulus is positive. Taking its logarithm shows that the approximating Gaussian variances converge to a finite $V$. [The transfer theorem](../../ParticleWeightedTransfer.lean) uses one eligible selector to identify $V$ and the common bounded laws for the rest. The finite search agrees with the first hit outside a vanishing deadline miss event.

For the posterior use [the normalised contrast](../../ParticleWeightedPosterior.lean) $G=L(u-A/Z)/Z$. It has prior mean zero and inherits (1) by linearity with bounded $L$. Whenever $T_J(L)>0$,
$$
 \sqrt N\,\big(T_J(Lu)/T_J(L)-A/Z\big)
 =\sqrt N\,T_J(G)\,Z/T_J(L).
$$
The denominator converges in probability to $Z>0$. [The ratio reduction](../../ParticleIntrinsicRatio.lean) accounts for the fallback and applies Slutsky's theorem. Only the proof uses bounded approximations. The actual output is unchanged.

The proof uses the location of the singularity. The unbounded residual vanishes for $z\ge e^{-H}/4$. With probability tending to one it enters only the live remainder through the horizon and contributes zero to the deleted sum. A singularity among early deletions would need a different estimate.

The laws are marginal. Convergence of the approximating Gaussian variances does not imply convergence of $N$ times the variance of the original report. Scaled bias, actual variance, strict positivity and studentisation remain open here. Unbounded evidence requires a separate stopping analysis.

## Lean calls

The public entry point for the radial power uses an existing lift. The law `WeightedLaws` pairs the two marginal limits.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Menu ParticleReview.Intrinsic MeasureTheory Set
example {m : ℕ} {hm : 0 < m} {δ γ : ℝ} (D : Run coin down hm)
    (hδ : 0 < δ) (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ t, WeightedLaws D δ t (power γ) (∫ x, up x * power γ x ∂prior coin) := by
  obtain ⟨t,stop⟩ := ((increasing coin).compare D).stopped hδ
  exact ⟨t,power_raw D hδ stop hγ⟩
```

For a given `stop` use `power_reports D hδ stop hγ hg bg` with `hg : Measurable g` and `bg : ∀ y, |g y| ≤ 1`. The general product call is `root_product D hH hf h2 hb hg bg`. If `ha : RootApprox D H (fun x => up x * u x)`, use `ha.reports hu hδ stop ht` with `ht : t < H`. These calls assume `[MeasurableEq (ℝ × Y)]` for a supplied lift. The sampler construction uses a standard Borel auxiliary space.

```lean
import ParticleExtensions
open NestedSampling ParticleReview ParticleReview.Menu ParticleReview.Intrinsic
open MeasureTheory ProbabilityTheory Filter Set
example {m : ℕ} {hm : 0 < m} {δ γ t : ℝ} (D : Run signs down hm)
    (hδ : 0 < δ) (stop : D.MixStopped up (reference (prior signs) down) δ t)
    (hγ : γ ∈ Ioo (0:ℝ) (1/2)) :
    ∃ W : ℝ, 0 ≤ W ∧
      let C := (increasing signs).fitted
      let J := D.mixed.targetIndex C up δ
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        D.mixed.targetPosterior C up (fun x => power γ x * cylinderSign {0} (fun _ => 1) x.2)
          n ζ (J n ζ)) atTop id (targetLaw (Plateau.witness m hm) (prior signs))
          (gaussianReal 0 W.toNNReal) := by
  obtain ⟨_,W,_,hW,both⟩ := bit_power D hδ stop hγ 0
  exact ⟨W,hW,by simpa using (both _ ((increasing signs).compare D).fitted).1.2⟩
```

For the reference use `both _ ((increasing signs).compare D).reference`. For either rule, `.1.1` and `.1.2` select the total and posterior at the uncapped search. Use `.2 b hb` for a finite deadline and then `.1` or `.2` for the statistic. The required margin is `hb : ∃ s > t, ∀ᶠ n in atTop, s ≤ b n`.

## Checks

[The contracts](WeightedTargets.lean) expand the all-population bound and the laws for both selectors at both searches. [Exact enumeration](check_weighted.py) uses four discrete ranks with correct strict passing masses at the two tested cuts. An asymmetric signed weight makes the birth second moment sensitive to auxiliary refreshment. The checks include equal-rank rejections, distinct votes for repeated locations, the initial energy and complete frozen path laws through three births. See the [project recheck](next-session.md#recheck-from-the-project-root).
