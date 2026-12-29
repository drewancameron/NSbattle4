module

public import ParticleAdaptiveBirth
public import RefreshPredictionDrift
public import BirthMartingale
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # Innovations and conditional cross moments on predictable rows

G2T.3 conditions on the deletion order. The completed-history covariance
is its conditional average over that order, even at distinct tied sites. -/

@[expose] public section
noncomputable section
open MeasureTheory
open NestedSampling NestedSampling.ProofPlan
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

/-- The schedule is frozen before the seed, conditional on the order and past. -/
def predict (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  let X := S.live n ω k
  let o := (ω.2 k).1
  survivorRefreshMean M (S.select n k X o).moves X o f

theorem abs_predict_le (n k : ℕ) {f : Point d → ℝ}
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) :
    |S.predict n k f ω| ≤ B :=
  (S.select n k (S.live n ω k) (ω.2 k).1).abs_survivorRefreshMean_le _ _ hb

theorem predict_eq_integral (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) (ω : Noise M.toSamplerData n) :
    S.predict n k f ω = ∫ x, f x ∂S.survivorKernel n k (S.live n ω k,(ω.2 k).1) :=
  (S.integral_survivorKernel n k _ _ _ hf hb).symm

theorem borelBirthLaw (n k : ℕ) (f : Point d → ℝ) (hf : Measurable f)
    (hb : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    let μ := runLaw M.toSamplerData n
    let G := deletionSigma M.toSamplerData n k
    Measurable[G] (S.predict n k f) ∧ Integrable (fun ω => f (S.birth n ω (k+1))) μ ∧
    Integrable (S.predict n k f) μ ∧
    μ[fun ω => f (S.birth n ω (k+1)) | G] =ᵐ[μ] S.predict n k f := by
  intro μ G
  obtain ⟨B,hB⟩ := hb
  have ho : Measurable[G] (fun ω : Noise M.toSamplerData n => (ω.2 k).1) :=
    (comap_measurable (deletionHistory M.toSamplerData n k)).snd.snd
  have hp : Measurable[G] (S.predict n k f) := by
    rw [funext (S.predict_eq_integral n k hf hB)]
    exact (hf.stronglyMeasurable.integral_kernel (κ := S.survivorKernel n k)).measurable.comp
      ((S.measurable_live_deletionHistory n k).prodMk ho)
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  exact ⟨hp, .of_bound (hf.comp (S.measurable_birth n _)).aestronglyMeasurable B
      (ae_of_all _ fun _ => hB _),
    .of_bound (hp.mono hG le_rfl).aestronglyMeasurable B (ae_of_all _ (S.abs_predict_le n k hB)),
    S.condExp_birth n k f hf ⟨B,hB⟩⟩

/-- The innovation indexed by k uses the newborn at event k+1 and its survivor-average
prediction conditional on that event's deletion history. -/
def birthInnovation (n k : ℕ) (f : Point d → ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  f (S.birth n ω (k+1)) - S.predict n k f ω

theorem measurable_birthInnovation_completed (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (S.birthInnovation n k f) := by
  have hsub := deletionSigma_le_completed_succ M.toSamplerData n k
  have hX := (S.measurable_live_deletionHistory n k).mono hsub le_rfl
  have he : Measurable[completedFiltration M.toSamplerData n (k+1)] (fun ω : Noise M.toSamplerData n => ω.2 k) :=
    ((measurable_pi_apply (Fin.last k)).comp measurable_snd).comp
      (comap_measurable (completedHistory M.toSamplerData n (k+1)))
  have hbirth := @measurable_eventBirth_comp d n M S (Noise M.toSamplerData n)
    (completedFiltration M.toSamplerData n (k+1)) k _ _ hX he
  exact (hf.comp hbirth).sub ((S.borelBirthLaw n k f hf hb).1.mono hsub le_rfl)

theorem integrable_birthInnovation (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    Integrable (S.birthInnovation n k f) (runLaw M.toSamplerData n) := by
  obtain ⟨_, hpay, hpred, _⟩ := S.borelBirthLaw n k f hf hb
  exact hpay.sub hpred

/-- The innovation at event k+1 has zero conditional expectation given its deletion history. -/
theorem condExp_birthInnovation_deletion (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (runLaw M.toSamplerData n)[S.birthInnovation n k f | deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] 0 := by
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans ((completedFiltration M.toSamplerData n).le _)
  obtain ⟨hmp, hpay, hpred, _⟩ := S.borelBirthLaw n k f hf hb
  refine (condExp_sub hpay hpred (deletionSigma M.toSamplerData n k)).trans ?_
  rw [condExp_of_stronglyMeasurable hm hmp.stronglyMeasurable hpred]
  filter_upwards [S.condExp_birth n k f hf hb] with ω hω
  exact sub_eq_zero.mpr hω

/-- Conditional centering also holds given the completed events through k. -/
theorem condExp_birthInnovation_completed (n k : ℕ)
    (f : Point d → ℝ) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    (runLaw M.toSamplerData n)[S.birthInnovation n k f | completedFiltration M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] 0 := by
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans ((completedFiltration M.toSamplerData n).le _)
  refine (condExp_condExp_of_le (completed_le_deletionSigma M.toSamplerData n k) hm).symm.trans ?_
  exact (condExp_congr_ae (S.condExp_birthInnovation_deletion n k f hf hb)).trans
    (Filter.EventuallyEq.of_eq condExp_zero)

/-- A bounded test gives a uniformly bounded birth innovation on every run. -/
theorem abs_birthInnovation_le (n k : ℕ) (f : Point d → ℝ)
    {C : ℝ} (hb : ∀ x, |f x| ≤ C) (ω : Noise M.toSamplerData n) : |S.birthInnovation n k f ω| ≤ 2 * C := by
  have hp := S.abs_predict_le n k hb ω
  exact (abs_sub _ _).trans (by linarith [hb (S.birth n ω (k+1))])

/-- Conditional covariance given the deletion order for event k+1.
The three predictions are averaged over the same set of surviving labels. -/
def birthPredictableCov (n k : ℕ) (f g : Point d → ℝ)
    (ω : Noise M.toSamplerData n) : ℝ :=
  let prediction f := S.predict n k f ω
  prediction (f * g) - prediction f * prediction g

/-- Products of two bounded innovations are integrable, also for different event indices. -/
theorem integrable_birthInnovation_mul (n r s : ℕ)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    Integrable (S.birthInnovation n r f * S.birthInnovation n s g) (runLaw M.toSamplerData n) := by
  have hmeas := (S.measurable_birthInnovation_completed n r f hf hbf).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl
  obtain ⟨C, hC⟩ := hbf
  exact (S.integrable_birthInnovation n s g hg hbg).bdd_mul hmeas.aestronglyMeasurable
    (ae_of_all _ (S.abs_birthInnovation_le n r f hC))

/-- The conditional cross moment of the two centred tests at event k+1 equals the
survivor prediction of their product minus the product of their predictions. -/
theorem condExp_birthInnovation_mul (n k : ℕ) (f g : Point d → ℝ)
    (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (runLaw M.toSamplerData n)[S.birthInnovation n k f * S.birthInnovation n k g | deletionSigma M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] S.birthPredictableCov n k f g := by
  let μ := runLaw M.toSamplerData n
  have hm :=
    (deletionSigma_le_completed_succ M.toSamplerData n k).trans ((completedFiltration M.toSamplerData n).le _)
  let payoff (t : Point d → ℝ) (ω : Noise M.toSamplerData n) := t (S.birth n ω (k+1))
  let pred (t : Point d → ℝ) (ω : Noise M.toSamplerData n) := S.predict n k t ω
  obtain ⟨Cf, hCf⟩ := hbf
  obtain ⟨Cg, hCg⟩ := hbg
  have hfg : ∃ C : ℝ, ∀ x, |(f*g) x| ≤ C := by
    refine ⟨Cf*Cg, fun x => ?_⟩
    exact (abs_mul (f x) (g x)).trans_le (mul_le_mul (hCf x) (hCg x)
      (abs_nonneg _) ((abs_nonneg _).trans (hCf x)))
  have mf : Measurable[deletionSigma M.toSamplerData n k] (pred f) := (S.borelBirthLaw n k f hf ⟨_, hCf⟩).1
  have mg : Measurable[deletionSigma M.toSamplerData n k] (pred g) := (S.borelBirthLaw n k g hg ⟨_, hCg⟩).1
  have intPay : Integrable (payoff f) μ := (S.borelBirthLaw n k f hf ⟨_, hCf⟩).2.1
  have intProd : Integrable (payoff (f*g)) μ := (S.borelBirthLaw n k (f*g) (hf.mul hg) hfg).2.1
  have intY := S.integrable_birthInnovation n k g hg ⟨_, hCg⟩
  have intCross : Integrable (payoff f * pred g) μ := intPay.mul_bdd
    ((mg.mono hm le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => S.abs_predict_le n k hCg ω)
  have intLast : Integrable (pred f * S.birthInnovation n k g) μ := intY.bdd_mul
    ((mf.mono hm le_rfl).aestronglyMeasurable)
    (ae_of_all _ fun ω => S.abs_predict_le n k hCf ω)
  have expand : S.birthInnovation n k f * S.birthInnovation n k g =
      payoff (f*g) - payoff f * pred g - pred f * S.birthInnovation n k g := by
    funext ω
    simp only [birthInnovation, payoff, pred, Pi.sub_apply, Pi.mul_apply]
    ring
  rw [expand]
  refine (condExp_sub (intProd.sub intCross) intLast (deletionSigma M.toSamplerData n k)).trans ?_
  filter_upwards [condExp_sub intProd intCross (deletionSigma M.toSamplerData n k),
    condExp_mul_of_stronglyMeasurable_right (m := deletionSigma M.toSamplerData n k) mg.stronglyMeasurable intCross intPay,
    condExp_mul_of_stronglyMeasurable_left (m := deletionSigma M.toSamplerData n k) mf.stronglyMeasurable intLast intY,
    S.condExp_birth n k (f*g) (hf.mul hg) hfg, S.condExp_birth n k f hf ⟨_, hCf⟩,
    S.condExp_birthInnovation_deletion n k g hg ⟨_, hCg⟩] with ω hadd hcross hlast hprod hpay hzero
  change μ[payoff (f*g) | deletionSigma M.toSamplerData n k] ω = pred (f*g) ω at hprod
  change μ[payoff f | deletionSigma M.toSamplerData n k] ω = pred f ω at hpay
  change μ[S.birthInnovation n k g | deletionSigma M.toSamplerData n k] ω = 0 at hzero
  simp only [Pi.sub_apply, Pi.mul_apply] at hadd hcross hlast ⊢
  rw [hadd, hlast, hcross, hprod, hpay, hzero, mul_zero, sub_zero]
  rfl

/-- Before the deletion order is drawn, the conditional cross moment averages the
deletion-history covariance over that order. -/
theorem condExp_birthInnovation_mul_completed (n k : ℕ)
    (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (runLaw M.toSamplerData n)[S.birthInnovation n k f * S.birthInnovation n k g | completedFiltration M.toSamplerData n k]
      =ᵐ[runLaw M.toSamplerData n] (runLaw M.toSamplerData n)[S.birthPredictableCov n k f g | completedFiltration M.toSamplerData n k] := by
  have hm := (deletionSigma_le_completed_succ M.toSamplerData n k).trans ((completedFiltration M.toSamplerData n).le _)
  exact (condExp_condExp_of_le (completed_le_deletionSigma M.toSamplerData n k) hm).symm.trans
    (condExp_congr_ae (S.condExp_birthInnovation_mul n k f g hf hg hbf hbg))

end ParticleReview.AdaptiveRule
