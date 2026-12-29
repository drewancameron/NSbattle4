module

public import ParticleModerateModeMissKernel
import all ParticleLateRareSurvival
import BirthMartingale

/-! # Staying outside a moving mode through a fixed number of births

Absence refers to the whole history. A label may be replaced after
entering the mode, so absence from the last cloud alone would not
certify this event. -/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {S : Set (Point d)}

theorem mode_initial_miss (n : ℕ) (hS : MeasurableSet S) :
    (runLaw M.toSamplerData n).real {ω | ∀ i, ω.1 i ∉ S} = (1 - M.prior.real S)^(n+2) := by
  have he : {ω : Noise M.toSamplerData n | ∀ i, ω.1 i ∉ S} =
      (univ.pi fun _ : Label n => Sᶜ) ×ˢ univ := by
    ext ω
    simp [mem_pi]
  rw [he,measureReal_def,runLaw,Measure.prod_prod,measure_univ,mul_one,
    Measure.pi_pi,Finset.prod_const,Finset.card_univ,Fintype.card_fin,ENNReal.toReal_pow]
  exact congrArg (· ^ (n+2)) (probReal_compl_eq_one_sub (μ := M.prior) hS)

private def missed (S : Set (Point d)) (n k : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∀ l ≤ k, ∀ i, live M.toSamplerData n ω l i ∉ S}

private theorem missed_step {n : ℕ} {C : ℝ} (k : ℕ) (hS : MeasurableSet S)
    (hp : ∀ (X : Label n → Point d) (o : OrderCode n), (∀ i, X i ∉ S) →
      survivorBirthMean M.toSamplerData X o (S.indicator (fun _ => (1:ℝ))) ≤ C) :
    (1-C) * (runLaw M.toSamplerData n).real (missed M S n k) ≤
      (runLaw M.toSamplerData n).real (missed M S n (k+1)) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let A := missed M S n k
  let E := {ω | birth D n ω (k+1) ∈ S}
  have hA : MeasurableSet[deletionSigma D n k] A := by
    let : MeasurableSpace (Noise D n) := deletionSigma D n k
    unfold A missed
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro l
    rw [Set.ofPred_forall]
    apply MeasurableSet.iInter
    intro hl
    have hd : deletionSigma D n l ≤ deletionSigma D n k := by
      rcases hl.eq_or_lt with he|he
      · exact he ▸ le_rfl
      exact (deletionSigma_le_completed_succ D n l).trans
        (((completedFiltration D n).mono he).trans (completed_le_deletionSigma D n k))
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun _ =>
      ((measurable_live_deletionHistory D n l).mono hd le_rfl).eval hS.compl
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hE : MeasurableSet E := measurable_birth D n _ hS
  let f := S.indicator (fun _ => (1:ℝ))
  have hf : Measurable f := measurable_const.indicator hS
  have bf (y) : |f y| ≤ 1 := by
    by_cases hy : y ∈ S <;> simp [f,hy]
  have hi := (borelBirthLaw D n k _ hf ⟨1,bf⟩).2.1
  have he : μ.real (A ∩ E) ≤ C * μ.real A := by
    rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,
      integral_indicator (hG _ hA)]
    change (∫ ω in A, f (birth D n ω (k+1)) ∂μ) ≤ _
    rw [← setIntegral_condExp hG hi hA,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_of_ae (condExp_birth D n k _ hf ⟨1,bf⟩),
      ae_restrict_mem (hG _ hA)] with ω hg hω
    rw [hg]
    exact hp _ _ (hω k le_rfl)
  have hs : A \ E ⊆ missed M S n (k+1) := by
    rintro ω ⟨hw,hu⟩ l hl i
    rcases lt_or_eq_of_le hl with h|h
    · exact hw l (by omega) i
    subst l
    rw [live]
    simp only [Function.update_apply]
    split
    · exact hu
    exact hw k le_rfl _
  refine le_trans ?_ (measureReal_mono hs)
  change (1-C) * μ.real A ≤ μ.real (A \ E)
  linarith only [he,measureReal_inter_add_sdiff (μ := μ) (s := A) hE]

theorem gaussian_mode_survival :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) {S : Set (Point d)}, MeasurableSet S →
      (∀ x ∈ S, M.mass x < r 1) → M.prior.real S ≤ 1/2 → C * M.prior.real S ≤ 1/2 →
      exp (-2 * (population n + C*k) * M.prior.real S) ≤
        (runLaw M.toSamplerData n).real {ω | ∀ l ≤ k, ∀ i, live M.toSamplerData n ω l i ∉ S} := by
  obtain ⟨C,hC,h⟩ := gaussian_mode_prediction M
  refine ⟨C,hC,?_⟩
  intro n k S hS hs ha hsmall
  have h0 : 0 ≤ M.prior.real S := measureReal_nonneg
  induction k with
  | zero =>
    have hz : missed M S n 0 = {ω | ∀ i, ω.1 i ∉ S} := by
      ext ω; simp [missed,live]
    change _ ≤ (runLaw M.toSamplerData n).real (missed M S n 0)
    rw [hz,mode_initial_miss M n hS]
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (survival_exp h0 ha) (n+2))
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    unfold population
    push_cast
    exact le_of_eq (by ring)
  | succ k ih =>
    apply le_trans _ (missed_step M k hS (h S hS hs))
    apply le_trans _ (mul_le_mul (survival_exp (mul_nonneg hC.le h0) hsmall)
      ih (exp_pos _).le (by linarith only [hsmall]))
    rw [← exp_add]
    apply exp_le_exp.mpr
    push_cast
    exact le_of_eq (by ring)

end ParticleReview.Shrinking
