module

public import ParticleLateRareHit
import all ParticleLateEntry

/-! # A lower probability of missing a Gaussian rank cut

On every prefix with no visit, the next birth enters with probability
at most C a. Iterating the conditional inequality gives a lower bound
that stays positive when (N+k)a remains bounded. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set NestedSampling Real
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private def outside (a : ℝ) (n k : ℕ) : Set (Noise M.toSamplerData n) :=
  {ω | ∀ l ≤ k, ∀ i, a ≤ M.mass (live M.toSamplerData n ω l i)}

private theorem outside_step {n : ℕ} {a C : ℝ} (k : ℕ)
    (hp : ∀ (X : Label n → Point d) (o : OrderCode n), (∀ i, a ≤ M.mass (X i)) →
      survivorBirthMean M.toSamplerData X o (rankMark M a) ≤ C) :
    (1-C) * (runLaw M.toSamplerData n).real (outside M a n k) ≤
      (runLaw M.toSamplerData n).real (outside M a n (k+1)) := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let A := outside M a n k
  let E := {ω | M.mass (birth D n ω (k+1)) < a}
  have hA : MeasurableSet[deletionSigma D n k] A := by
    let : MeasurableSpace (Noise D n) := deletionSigma D n k
    unfold A outside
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
    exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const
      (M.measurable_mass.comp ((measurable_live_deletionHistory D n l).mono hd le_rfl).eval)
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hE : MeasurableSet E := measurableSet_lt
    (M.measurable_mass.comp (measurable_birth D n _)) measurable_const
  have hf := rankMark_measurable M a
  have bf := rankMark_bound M a
  have hi := (borelBirthLaw D n k _ hf ⟨1,bf⟩).2.1
  have he : μ.real (A ∩ E) ≤ C * μ.real A := by
    rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,
      integral_indicator (hG _ hA)]
    change (∫ ω in A, rankMark M a (birth D n ω (k+1)) ∂μ) ≤ _
    rw [← setIntegral_condExp hG hi hA,mul_comm,← smul_eq_mul,← setIntegral_const]
    apply integral_mono_ae integrable_condExp.integrableOn (integrable_const _)
    filter_upwards [ae_restrict_of_ae (condExp_birth D n k _ hf ⟨1,bf⟩),
      ae_restrict_mem (hG _ hA)] with ω hg hω
    rw [hg]
    exact hp _ _ (hω k le_rfl)
  have hs : A \ E ⊆ outside M a n (k+1) := by
    rintro ω ⟨hw,hu⟩ l hl i
    rcases lt_or_eq_of_le hl with h|h
    · exact hw l (by omega) i
    subst l
    rw [live]
    simp only [Function.update_apply]
    split
    · exact le_of_not_gt hu
    exact hw k le_rfl _
  refine le_trans ?_ (measureReal_mono hs)
  change (1-C) * μ.real A ≤ μ.real (A \ E)
  linarith only [he,measureReal_inter_add_sdiff (μ := μ) (s := A) hE]

private theorem survival_exp {x : ℝ} (hx : 0 ≤ x) (hu : x ≤ 1/2) :
    exp (-2*x) ≤ 1-x := by
  rw [neg_mul,exp_neg,inv_le_iff_one_le_mul₀ (exp_pos _)]
  apply le_trans _ (mul_le_mul_of_nonneg_left (add_one_le_exp _) (by linarith only [hu]))
  nlinarith only [mul_nonneg hx (sub_nonneg.mpr hu)]

theorem gaussian_visit_survival :
    ∃ C : ℝ, 0 < C ∧ ∀ (n k : ℕ) {a : ℝ}, 0 < a → a ≤ r 1 → a ≤ 1/2 → C*a ≤ 1/2 →
      exp (-2 * (population n + C*k)*a) ≤ (runLaw M.toSamplerData n).real {ω |
        ∀ l ≤ k, ∀ i, a ≤ M.mass (live M.toSamplerData n ω l i)} := by
  obtain ⟨C,hC,h⟩ := new_visit_prediction M
  refine ⟨C+1,by positivity,?_⟩
  intro n k a ha ha' ha'' hsmall
  have hr : r (-log a) = a := by rw [r,neg_neg,exp_log ha]
  have hb : 1 ≤ -log a := by
    have hx := log_le_log ha ha'
    rw [r,log_exp] at hx
    linarith
  have hh := h (-log a) hb (n := n)
  rw [hr] at hh
  induction k with
  | zero =>
    have hz : outside M a n 0 = {ω | ∀ i, a ≤ M.mass (ω.1 i)} := by
      ext ω; simp [outside,live]
    change _ ≤ (runLaw M.toSamplerData n).real (outside M a n 0)
    rw [hz,no_initial_point_prob M n ⟨ha.le,by linarith⟩]
    apply le_trans _ (pow_le_pow_left₀ (exp_pos _).le (survival_exp ha.le ha'') (n+2))
    rw [← exp_nat_mul]
    apply exp_le_exp.mpr
    unfold population
    push_cast
    exact le_of_eq (by ring)
  | succ k ih =>
    have hp := outside_step M k hh
    refine le_trans ?_ hp
    apply le_trans _ (mul_le_mul (survival_exp (mul_nonneg hC ha.le)
      (by linarith only [hsmall,ha])) ih (exp_pos _).le (by linarith [ha,hsmall]))
    rw [← exp_add]
    apply exp_le_exp.mpr
    push_cast
    linarith only [ha]

end ParticleReview.Shrinking
