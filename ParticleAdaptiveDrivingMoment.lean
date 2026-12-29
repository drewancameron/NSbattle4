module

public import ParticleAdaptiveRecursion
public import InitialCovariance
import RecordDomination
import StoppingMeasurability
import Mathlib.MeasureTheory.Function.ConditionalExpectation.PullOut

/-! # The general prefix estimate for G2T.52 on adaptive rows

Birth index j denotes event j+1. The orthogonal sum uses deletion-conditional
covariances on each rule's own cloud and a uniform choice among surviving labels.
ParticleAdaptiveNoise applies the prefix estimate to the oracle backward tests
at each event's right endpoint. ParticleAdaptiveRecordCLT uses the corresponding
driving vector for the path comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set
open NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (R : AdaptiveRule M)

/-- A bounded multiplier known after k events is orthogonal to the next
innovation. This includes bounded initial statistics and powers of prior sums. -/
theorem completed_mul_birthInnovation (n k : ℕ)
    {X : Noise M.toSamplerData n → ℝ}
    (hX : Measurable[completedFiltration M.toSamplerData n k] X)
    {C : ℝ} (hb : ∀ ω, |X ω| ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) (hbf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    Integrable (X * R.birthInnovation n k f) (runLaw M.toSamplerData n) ∧
    (∫ ω, X ω * R.birthInnovation n k f ω ∂runLaw M.toSamplerData n) = 0 := by
  let μ := runLaw M.toSamplerData n
  let F := completedFiltration M.toSamplerData n
  let Y := R.birthInnovation n k f
  have hY : Integrable Y μ := R.integrable_birthInnovation n k f hf hbf
  have hXY : Integrable (X * Y) μ := hY.bdd_mul
    (hX.mono (F.le k) le_rfl).aestronglyMeasurable (ae_of_all _ hb)
  have hzero : μ[X * Y | F k] =ᵐ[μ] 0 := by
    refine (condExp_mul_of_stronglyMeasurable_left hX.stronglyMeasurable hXY hY).trans ?_
    filter_upwards [R.condExp_birthInnovation_completed n k f hf hbf] with ω hω
    exact mul_eq_zero_of_right _ hω
  exact ⟨hXY, (integral_condExp (f := X * Y) (F.le k)).symm.trans
    ((integral_congr_ae hzero).trans (by simp))⟩

theorem integral_birthInnovation_mul_eq_zero (n : ℕ)
    {r s : ℕ} (hrs : r < s) (f g : Point d → ℝ) (hf : Measurable f) (hg : Measurable g)
    (hbf : ∃ C : ℝ, ∀ x, |f x| ≤ C) (hbg : ∃ C : ℝ, ∀ x, |g x| ≤ C) :
    (∫ ω, R.birthInnovation n r f ω * R.birthInnovation n s g ω ∂runLaw M.toSamplerData n) = 0 := by
  have hm := (R.measurable_birthInnovation_completed n r f hf hbf).mono
    ((completedFiltration M.toSamplerData n).mono hrs) le_rfl
  exact (R.completed_mul_birthInnovation n s hm
    (R.abs_birthInnovation_le n r f hbf.choose_spec) hg hbg).2

/-- Exact covariance isometry for any finite set of birth events with deterministic
event-dependent tests. Taking S = range k sums the first k completed replacements. -/
theorem integral_birthInnovation_sum_mul (n : ℕ) (S : Finset ℕ)
    (f g : ℕ → Point d → ℝ) (hf : ∀ k, Measurable (f k)) (hg : ∀ k, Measurable (g k))
    (hbf : ∀ k, ∃ C : ℝ, ∀ x, |f k x| ≤ C) (hbg : ∀ k, ∃ C : ℝ, ∀ x, |g k x| ≤ C) :
    (∫ ω, (∑ r ∈ S, R.birthInnovation n r (f r) ω) * (∑ s ∈ S, R.birthInnovation n s (g s) ω)
      ∂runLaw M.toSamplerData n) = ∫ ω, ∑ r ∈ S, R.birthPredictableCov n r (f r) (g r) ω ∂runLaw M.toSamplerData n := by
  let μ := runLaw M.toSamplerData n
  let X r := R.birthInnovation n r (f r)
  let Y s := R.birthInnovation n s (g s)
  let cov r := R.birthPredictableCov n r (f r) (g r)
  have hXY (r s) : Integrable (fun ω => X r ω * Y s ω) μ :=
    R.integrable_birthInnovation_mul n r s _ _ (hf r) (hg s) (hbf r) (hbg s)
  have heq (r) : μ[X r * Y r | deletionSigma M.toSamplerData n r] =ᵐ[μ] cov r :=
    R.condExp_birthInnovation_mul n r _ _ (hf r) (hg r) (hbf r) (hbg r)
  have hdiag (r) : (∫ ω, X r ω * Y r ω ∂μ) = ∫ ω, cov r ω ∂μ :=
    (integral_condExp ((deletionSigma_le_completed_succ M.toSamplerData n r).trans
      ((completedFiltration M.toSamplerData n).le _))).symm.trans (integral_congr_ae (heq r))
  have hoff (r s) (hrs : r ≠ s) : (∫ ω, X r ω * Y s ω ∂μ) = 0 := by
    rcases lt_or_gt_of_ne hrs with h | h
    · exact R.integral_birthInnovation_mul_eq_zero n h _ _ (hf r) (hg s) (hbf r) (hbg s)
    · simpa only [mul_comm] using
        R.integral_birthInnovation_mul_eq_zero n h _ _ (hg s) (hf r) (hbg s) (hbf r)
  change (∫ ω, (∑ r ∈ S, X r ω) * (∑ s ∈ S, Y s ω) ∂μ) = ∫ ω, ∑ r ∈ S, cov r ω ∂μ
  simp_rw [Finset.sum_mul, Finset.mul_sum]
  rw [integral_finsetSum S (fun r _ => integrable_finsetSum S fun s _ => hXY r s),
    integral_finsetSum _ (fun r _ => integrable_condExp.congr (heq r))]
  apply Finset.sum_congr rfl
  intro r hr
  rw [integral_finsetSum _ (fun s _ => hXY r s),
    Finset.sum_eq_single_of_mem r hr (fun s _ h => hoff r s h.symm)]
  exact hdiag r

/-- Deterministic event-dependent tests bounded by B have a birth martingale
sum with second moment at most k B². -/
theorem integral_birthInnovation_sum_sq_le (n k : ℕ)
    (g : ℕ → Point d → ℝ) (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (hb : ∀ j x, |g j x| ≤ B) :
    (∫ ω, (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)^2 ∂runLaw M.toSamplerData n) ≤ k * B^2 := by
  have hgb j : ∃ C : ℝ, ∀ x, |g j x| ≤ C := ⟨B, hb j⟩
  rw [show (fun ω => (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)^2) =
    (fun ω => (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω) *
      (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω)) from by funext ω; ring,
    R.integral_birthInnovation_sum_mul n _ g g hg hg hgb hgb]
  have hi (j) : Integrable (R.birthPredictableCov n j (g j) (g j)) (runLaw M.toSamplerData n) :=
    integrable_condExp.congr (R.condExp_birthInnovation_mul n j _ _ (hg _) (hg _) (hgb _) (hgb _))
  calc
    _ ≤ ∫ _ : Noise M.toSamplerData n, ∑ _j ∈ Finset.range k, B^2 ∂runLaw M.toSamplerData n := by
      apply integral_mono (integrable_finsetSum _ fun j _ => hi _) (integrable_const _)
      intro ω
      apply Finset.sum_le_sum
      intro j _
      have h := R.abs_predict_le n j (f := g j * g j)
        (B := B^2) (fun x => by simpa only [Pi.mul_apply, ← sq, abs_sq] using
          (sq_le_sq.mpr (by simpa only [abs_of_nonneg ((abs_nonneg _).trans (hb j x))] using hb j x))) ω
      dsimp only [birthPredictableCov]
      exact (sub_le_self _ (mul_self_nonneg _)).trans ((le_abs_self _).trans h)
    _ = _ := by simp [nsmul_eq_mul]

theorem integral_initial_mul_birthInnovation (n k : ℕ)
    {h : (Label n → Point d) → ℝ} (hh : Measurable h) {C : ℝ} (hb : ∀ x, |h x| ≤ C)
    {f : Point d → ℝ} (hf : Measurable f) (hbf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    (∫ ω, h ω.1 * R.birthInnovation n k f ω ∂runLaw M.toSamplerData n) = 0 := by
  have hm : Measurable[completedFiltration M.toSamplerData n k]
      (fun ω : Noise M.toSamplerData n => h ω.1) :=
    hh.comp (comap_measurable (completedHistory M.toSamplerData n k)).fst
  exact (R.completed_mul_birthInnovation n k hm (fun ω => hb ω.1) hf hbf).2

/-- A finite row prefix with an initial test and deterministic event-dependent birth tests.
The two summands are scaled by their respective powers of the population size. -/
theorem integral_initial_add_birth_sum_sq_le (n k : ℕ)
    {f : Point d → ℝ} (hf : Measurable f) (g : ℕ → Point d → ℝ)
    (hg : ∀ j, Measurable (g j)) {B : ℝ}
    (bf : ∀ x, |f x| ≤ B) (bg : ∀ j x, |g j x| ≤ B) :
    let D := M.toSamplerData
    (∫ ω, (Real.sqrt (population n) * (NestedSampling.liveMean D n ω 0 f - ∫ x, f x ∂M.prior) +
      (∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω) / Real.sqrt (population n))^2
      ∂runLaw M.toSamplerData n) ≤ (1 + k / population n) * B^2 := by
  intro D
  let μ := runLaw M.toSamplerData n
  let N := population n
  let a := Real.sqrt N
  have hN : 0 < N := by dsimp [N, population]; positivity
  have ha : 0 < a := Real.sqrt_pos.mpr hN
  have ha2 : a^2 = N := Real.sq_sqrt hN.le
  let m := ∫ x, f x ∂M.prior
  let L (X : Label n → Point d) := (∑ i, f (X i)) / N - m
  let S (ω : Noise M.toSamplerData n) := ∑ j ∈ Finset.range k, R.birthInnovation n j (g j) ω
  have hLm : Measurable L :=
    ((Finset.measurable_sum _ fun i _ => hf.comp (measurable_pi_apply i)).div_const _).sub_const _
  have hL (X) : |L X| ≤ B + |m| := by
    unfold L
    refine (abs_sub _ _).trans (add_le_add_left ?_ _)
    rw [abs_div, abs_of_pos hN, div_le_iff₀ hN]
    refine (Finset.abs_sum_le_sum_abs _ _).trans ((Finset.sum_le_sum (fun i _ => bf (X i))).trans_eq ?_)
    simp [Label, N, population, nsmul_eq_mul, mul_comm]
  have hL₂ : MemLp (fun ω : Noise M.toSamplerData n => L ω.1) 2 μ := .of_bound
    (hLm.comp measurable_fst).aestronglyMeasurable _ (ae_of_all _ fun ω => hL ω.1)
  have hS₂ : MemLp S 2 μ := memLp_finsetSum _ fun j _ => MemLp.of_bound
    (R.integrable_birthInnovation n j (g j) (hg j) ⟨B,bg j⟩).aestronglyMeasurable _
    (ae_of_all _ (R.abs_birthInnovation_le n j (g j) (bg j)))
  have hcross : (∫ ω : Noise M.toSamplerData n, L ω.1 * S ω ∂μ) = 0 := by
    simp only [S, Finset.mul_sum]
    rw [integral_finsetSum]
    · exact Finset.sum_eq_zero fun j _ =>
        R.integral_initial_mul_birthInnovation n j hLm hL (hg j) ⟨B,bg j⟩
    · intro j _
      exact (R.integrable_birthInnovation n j _ (hg j) ⟨B,bg j⟩).bdd_mul
        (hLm.comp measurable_fst).aestronglyMeasurable (ae_of_all _ fun ω => hL ω.1)
  have hf₂ : MemLp f 2 M.prior := .of_bound hf.aestronglyMeasurable B (ae_of_all _ bf)
  have hmean : (∫ ω, NestedSampling.liveMean D n ω 0 f ∂μ) = m := by
    simpa [NestedSampling.recordMean, D, μ, m] using NestedSampling.integral_recordMean_zero M n hf bf
  have hvar : (∫ ω : Noise M.toSamplerData n, (L ω.1)^2 ∂μ) = variance f M.prior / N := by
    have h := covariance_initial_liveMean D n hf₂ hf₂
    rw [covariance_self (NestedSampling.measurable_liveMean D n 0 hf).aemeasurable,
      covariance_self hf.aemeasurable, variance_eq_integral (NestedSampling.measurable_liveMean D n 0 hf).aemeasurable,
      hmean] at h
    exact h
  have hprior : variance f M.prior ≤ B^2 := by
    apply (variance_le_expectation_sq hf.aestronglyMeasurable).trans
    exact (integral_mono hf₂.integrable_sq (integrable_const (B^2)) (fun x => by
      simpa using pow_le_pow_left₀ (abs_nonneg _) (bf x) 2)).trans_eq (by simp)
  have hbirth := R.integral_birthInnovation_sum_sq_le n k g hg bg
  change (∫ ω, S ω ^ 2 ∂μ) ≤ k * B^2 at hbirth
  change (∫ ω : Noise M.toSamplerData n, (a * L ω.1 + S ω / a)^2 ∂μ) ≤ _
  have he (ω : Noise M.toSamplerData n) : (a * L ω.1 + S ω / a)^2 =
      N * L ω.1^2 + 2 * (L ω.1 * S ω) + S ω^2 / N := by
    rw [← ha2]
    field_simp
    ring
  simp_rw [he]
  have i₁ : Integrable (fun ω : Noise M.toSamplerData n => N * L ω.1^2) μ := hL₂.integrable_sq.const_mul N
  have i₂ : Integrable (fun ω : Noise M.toSamplerData n => 2 * (L ω.1 * S ω)) μ :=
    (hL₂.integrable_mul hS₂).const_mul 2
  have i₁₂ : Integrable (fun ω : Noise M.toSamplerData n => N * L ω.1^2 + 2 * (L ω.1 * S ω)) μ := i₁.add i₂
  rw [integral_add i₁₂ (hS₂.integrable_sq.div_const N), integral_add i₁ i₂,
    integral_const_mul, integral_const_mul, integral_div, hcross, hvar]
  calc
    _ = variance f M.prior + (∫ ω, S ω ^ 2 ∂μ) / N := by field_simp; ring
    _ ≤ B^2 + k * B^2 / N := add_le_add hprior (div_le_div_of_nonneg_right hbirth hN.le)
    _ = _ := by dsimp [N]; ring

end ParticleReview.AdaptiveRule
