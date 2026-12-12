module

public import BirthMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Conditional covariance and the finite birth-innovation isometry -/

@[expose] public section

noncomputable section
open MeasureTheory
open scoped BigOperators

namespace NestedSampling
variable {d : ℕ}

/-- Conditional covariance given the deletion order for event k+1.
The three predictions are averaged over the same set of surviving labels. -/
def birthPredictableCov (D : SamplerData d) (n k : ℕ) (f g : Point d → ℝ)
    (ω : Noise D n) : ℝ :=
  let prediction := survivorBirthMean D (live D n ω k) (ω.2 k).1
  prediction (f * g) - prediction f * prediction g

/-- Products of two bounded innovations are integrable, also for different event indices. -/
theorem integrable_birthInnovation_mul (D : SamplerData d) (n r s : ℕ)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable (birthInnovation D n r f * birthInnovation D n s g) (runLaw D n) := by
  have hmeas := (measurable_birthInnovation_completed D n r f hf hbf).mono
    ((completedFiltration D n).le _) le_rfl
  obtain ⟨C, hC⟩ := hbf
  exact (integrable_birthInnovation D n s g hg hbg).bdd_mul hmeas.aestronglyMeasurable
    (ae_of_all _ (abs_birthInnovation_le D n r f hC))

/-- The conditional cross moment of the two centred tests at event k+1 equals the
survivor prediction of their product minus the product of their predictions. -/
theorem condExp_birthInnovation_mul (D : SamplerData d) (n k : ℕ) (f g : Point d → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (runLaw D n)[birthInnovation D n k f * birthInnovation D n k g | deletionSigma D n k]
      =ᵐ[runLaw D n] birthPredictableCov D n k f g := by
  let μ := runLaw D n
  have hm :=
    (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  let payoff (t : Point d → ℝ) (ω : Noise D n) := t (birth D n ω (k+1))
  let pred (t : Point d → ℝ) (ω : Noise D n) := survivorBirthMean D (live D n ω k) (ω.2 k).1 t
  obtain ⟨Cf, hCf⟩ := hbf
  obtain ⟨Cg, hCg⟩ := hbg
  have hfg : ∃ C : ℝ, ∀ x, |(f*g) x| ≤ C := by
    refine ⟨Cf*Cg, fun x => ?_⟩
    exact (abs_mul (f x) (g x)).trans_le (mul_le_mul (hCf x) (hCg x)
      (abs_nonneg _) ((abs_nonneg _).trans (hCf x)))
  have mf : Measurable[deletionSigma D n k] (pred f) := (borelBirthLaw D n k f hf ⟨_, hCf⟩).1
  have mg : Measurable[deletionSigma D n k] (pred g) := (borelBirthLaw D n k g hg ⟨_, hCg⟩).1
  have intPay : Integrable (payoff f) μ := (borelBirthLaw D n k f hf ⟨_, hCf⟩).2.1
  have intProd : Integrable (payoff (f*g)) μ := (borelBirthLaw D n k (f*g) (hf.mul hg) hfg).2.1
  have intY := integrable_birthInnovation D n k g hg ⟨_, hCg⟩
  have intCross : Integrable (payoff f * pred g) μ := intPay.mul_bdd
    ((mg.mono hm le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => abs_survivorBirthMean_le D _ _ g hCg)
  have intLast : Integrable (pred f * birthInnovation D n k g) μ := intY.bdd_mul
    ((mf.mono hm le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => abs_survivorBirthMean_le D _ _ f hCf)
  have expand : birthInnovation D n k f * birthInnovation D n k g =
      payoff (f*g) - payoff f * pred g - pred f * birthInnovation D n k g := by
    funext ω
    simp only [birthInnovation, payoff, pred, Pi.sub_apply, Pi.mul_apply]
    ring
  rw [expand]
  refine (condExp_sub (intProd.sub intCross) intLast (deletionSigma D n k)).trans ?_
  filter_upwards [condExp_sub intProd intCross (deletionSigma D n k),
    condExp_mul_of_stronglyMeasurable_right (m := deletionSigma D n k) mg.stronglyMeasurable intCross intPay,
    condExp_mul_of_stronglyMeasurable_left (m := deletionSigma D n k) mf.stronglyMeasurable intLast intY,
    condExp_birth D n k (f*g) (hf.mul hg) hfg, condExp_birth D n k f hf ⟨_, hCf⟩,
    condExp_birthInnovation_deletion D n k g hg ⟨_, hCg⟩] with ω hadd hcross hlast hprod hpay hzero
  change μ[payoff (f*g) | deletionSigma D n k] ω = pred (f*g) ω at hprod
  change μ[payoff f | deletionSigma D n k] ω = pred f ω at hpay
  change μ[birthInnovation D n k g | deletionSigma D n k] ω = 0 at hzero
  simp only [Pi.sub_apply, Pi.mul_apply] at hadd hcross hlast ⊢
  rw [hadd, hlast, hcross, hprod, hpay, hzero, mul_zero, sub_zero]
  rfl

/-- Before the deletion order is drawn, the conditional cross moment averages the
deletion-history covariance over that order. -/
theorem condExp_birthInnovation_mul_completed (D : SamplerData d) (n k : ℕ)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (runLaw D n)[birthInnovation D n k f * birthInnovation D n k g | completedFiltration D n k]
      =ᵐ[runLaw D n] (runLaw D n)[birthPredictableCov D n k f g | completedFiltration D n k] := by
  have hm := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  exact (condExp_condExp_of_le (completed_le_deletionSigma D n k) hm).symm.trans
    (condExp_congr_ae (condExp_birthInnovation_mul D n k f g hf hg hbf hbg))

/-- Exact covariance isometry for any finite set of birth events with deterministic
event-dependent tests. Taking S = range k sums the first k completed replacements. -/
theorem integral_birthInnovation_sum_mul (D : SamplerData d) (n : ℕ) (S : Finset ℕ)
    (f g : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hbf : ∀ k, ∃ C : ℝ, ∀ x, |f k x| ≤ C) (hbg : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C) :
    (∫ ω, (∑ r ∈ S, birthInnovation D n r (f r) ω) * (∑ s ∈ S, birthInnovation D n s (g s) ω)
      ∂runLaw D n) = ∫ ω, ∑ r ∈ S, birthPredictableCov D n r (f r) (g r) ω ∂runLaw D n := by
  let μ := runLaw D n
  let X r := birthInnovation D n r (f r)
  let Y s := birthInnovation D n s (g s)
  let cov r := birthPredictableCov D n r (f r) (g r)
  have hXY (r s) : Integrable (fun ω => X r ω * Y s ω) μ :=
    integrable_birthInnovation_mul D n r s _ _ (hf r) (hg s) (hbf r) (hbg s)
  have heq (r) : μ[X r * Y r | deletionSigma D n r] =ᵐ[μ] cov r :=
    condExp_birthInnovation_mul D n r _ _ (hf r) (hg r) (hbf r) (hbg r)
  have hdiag (r) : (∫ ω, X r ω * Y r ω ∂μ) = ∫ ω, cov r ω ∂μ :=
    (integral_condExp ((deletionSigma_le_completed_succ D n r).trans
      ((completedFiltration D n).le _))).symm.trans (integral_congr_ae (heq r))
  have hoff (r s) (hrs : r ≠ s) : (∫ ω, X r ω * Y s ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · exact integral_birthInnovation_mul_eq_zero D n h _ _ (hf r) (hg s) (hbf r) (hbg s)
    · simpa only [mul_comm] using
        integral_birthInnovation_mul_eq_zero D n h _ _ (hg s) (hf r) (hbg s) (hbf r)
  change (∫ ω, (∑ r ∈ S, X r ω) * (∑ s ∈ S, Y s ω) ∂μ) = ∫ ω, ∑ r ∈ S, cov r ω ∂μ
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum S (fun r _ => integrable_finsetSum S fun s _ => hXY r s),
    integral_finsetSum _ (fun r _ => integrable_condExp.congr (heq r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finsetSum _ (fun s _ => hXY r s),
    Finset.sum_eq_single_of_mem r hr (fun s _ h => hoff r s h.symm)]
  exact hdiag r

end NestedSampling
