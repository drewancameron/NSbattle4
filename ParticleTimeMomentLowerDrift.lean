module

public import ParticleTimeMomentLowerSeed
import RefreshDomination

/-! # Decay of the fraction of low likelihoods

On initialization with a good seed, each deletion of a low label has
a chance at least 1/(2N) of a high birth. There are at most N low
labels. Stop the innovation term once all low labels have gone.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (a : ℝ) {A : Set (Point d)}

private theorem time_low_step (n j : ℕ) (ω : Noise M.toSamplerData n)
    (hA : ∀ x ∈ A, a < M.likelihood x ∧ ∀ q, replacementTest M q (timeLow M a) x ≤ 1/2)
    (hg : ∃ i, ω.1 i ∈ A) :
    let S := RefreshSchedule.gaussian M
    let U (k : ℕ) := S.liveMean n ω k (timeLow M a)
    U (j+1) ≤ exp (-1/(2*population n^2)) * U j +
      (if M.likelihood (S.deleted n ω (j+1)) ≤ a then S.birthInnovation n j (timeLow M a) ω
       else 0) / population n := by
  intro S U
  have hN : 0 < population n := by unfold population; positivity
  have hl (k : ℕ) : 0 ≤ U k :=
    div_nonneg (Finset.sum_nonneg fun _ _ => timeLow_nonneg M a _) hN.le
  have hu : U j ≤ 1 := (le_abs_self _).trans (abs_liveMean S (timeLow_bound M a) n ω j)
  have hstep := S.population_mul_liveMean_succ_sub n ω j (timeLow M a)
  change population n * (U (j+1) - U j) = _ at hstep
  split
  · rename_i h
    have hp := time_low_prediction M a hA n j ω hg h
    have hd : timeLow M a (S.deleted n ω (j+1)) = 1 := ite_eq_left h
    rw [hd] at hstep
    refine le_trans ?_ (add_le_add (mul_le_mul_of_nonneg_right (Real.add_one_le_exp _)
      (hl j)) le_rfl)
    apply le_of_mul_le_mul_left _ hN
    rw [mul_add (population n) _ (_ / population n),mul_div_cancel₀ _ hN.ne',
      show population n * ((-1 / (2 * population n ^ 2) + 1) * U j) =
        population n * U j - 1 / (2 * population n) * U j by field_simp; ring]
    unfold RefreshSchedule.birthInnovation
    change survivorRefreshMean M S.moves (S.live n ω j) (ω.2 j).1 _ ≤ _ at hp
    linarith only [hp,hstep,mul_le_of_le_one_right
      (by positivity : 0 ≤ 1 / (2 * population n)) hu]
  · rename_i h
    have hh : U (j+1) = 0 := by
      unfold U RefreshSchedule.liveMean
      apply div_eq_zero_iff.mpr
      left
      apply Finset.sum_eq_zero
      intro i _
      refine ite_eq_right fun he => h (le_trans ?_ he)
      rw [← not_lt, M.likelihood_lt_iff_mass_lt,S.mass_deleted_succ]
      exact ((S.mass_live_le_currentMass n ω (j+1) i).trans
        (S.antitone_currentMass n ω (Nat.le_succ _))).not_gt
    rw [hh,zero_div,add_zero]
    exact mul_nonneg (exp_pos _).le (hl _)

private theorem time_seed_measurable (hA : MeasurableSet A) (n j : ℕ) :
    MeasurableSet[deletionSigma M.toSamplerData n j] {ω | ∃ i, ω.1 i ∈ A} := by
  let D := M.toSamplerData
  have hm : Measurable[deletionSigma D n j] (fun ω : Noise D n => ω.1) :=
    (comap_measurable (ProofPlan.deletionHistory D n j)).fst
  let : MeasurableSpace (Noise D n) := deletionSigma D n j
  rw [Set.ofPred_exists]
  exact MeasurableSet.iUnion fun _ => hm.eval hA

theorem time_seed_decay (hAm : MeasurableSet A)
    (hA : ∀ x ∈ A, a < M.likelihood x ∧ ∀ q, replacementTest M q (timeLow M a) x ≤ 1/2)
    (n k : ℕ) :
    (runLaw M.toSamplerData n).real {ω | (∃ i, ω.1 i ∈ A) ∧
      M.likelihood ((RefreshSchedule.gaussian M).deleted n ω (k+1)) ≤ a} ≤
        population n * exp (-(k:ℝ) / (2 * population n^2)) := by
  let D := M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let μ := runLaw D n
  let E := {ω : Noise D n | ∃ i, ω.1 i ∈ A}
  let U (j : ℕ) ω := S.liveMean n ω j (timeLow M a)
  let W (j : ℕ) := E.indicator (U j)
  have hf := timeLow_measurable M a
  have hb := timeLow_bound M a
  have hN : 0 < population n := by unfold population; positivity
  have hm (j : ℕ) := (deletionSigma_le_completed_succ D n j).trans
    ((completedFiltration D n).le _)
  have hE : MeasurableSet E := hm 0 _ (time_seed_measurable M hAm n 0)
  have hI (j) : Integrable (W j) μ :=
    (Integrable.of_bound (measurable_scheduled_liveMean S hf n j).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_liveMean S hb n ω j)).indicator hE
  have hn (j ω) : 0 ≤ W j ω := by
    unfold W
    apply indicator_nonneg
    intro η _
    exact div_nonneg (Finset.sum_nonneg fun i _ => timeLow_nonneg M a (S.live n η j i)) hN.le
  have hey (j : ℕ) : (∫ ω, W j ω ∂μ) ≤ exp (-(j:ℝ) / (2 * population n^2)) := by
    induction j with
    | zero =>
      simp only [Nat.cast_zero,neg_zero,zero_div,exp_zero]
      refine (integral_mono (hI 0) (integrable_const (1:ℝ)) ?_).trans_eq (by simp)
      intro ω
      by_cases h : ω ∈ E
      · unfold W
        rw [indicator_of_mem h]
        exact (le_abs_self _).trans (abs_liveMean S hb n ω 0)
      · unfold W
        rw [indicator_of_notMem h]
        exact zero_le_one
    | succ j ih =>
      let B := {ω | M.likelihood (S.deleted n ω (j+1)) ≤ a}
      let X := S.birthInnovation n j (timeLow M a)
      let Y := (E ∩ B).indicator X
      let c := exp (-1/(2*population n^2))
      have hc : 0 < c := exp_pos _
      have hB : MeasurableSet[deletionSigma D n j] (E ∩ B) :=
        (time_seed_measurable M hAm n j).inter (measurableSet_le
          ((PositivePayoff.likelihood M).measurable.comp (S.measurable_deleted_deletionHistory n j))
          measurable_const)
      have hi : Integrable X μ := S.integrable_birthInnovation n j _ hf ⟨1,hb⟩
      have hy : Integrable Y μ := hi.indicator (hm j _ hB)
      have hz : (∫ ω, Y ω ∂μ) = 0 := by
        unfold Y
        rw [integral_indicator (hm j _ hB),← setIntegral_condExp (hm j) hi hB,
          integral_congr_ae (ae_restrict_of_ae
            (S.condExp_birthInnovation_deletion n j _ hf ⟨1,hb⟩))]
        simp
      have hs (ω) : W (j+1) ω ≤ c * W j ω + Y ω / population n := by
        by_cases h : ω ∈ E
        · unfold W Y
          rw [indicator_of_mem h,indicator_of_mem h,← Set.indicator_indicator,
            indicator_of_mem h]
          change U (j+1) ω ≤ c * U j ω + (if M.likelihood (S.deleted n ω (j+1)) ≤ a
            then X ω else 0) / population n
          exact time_low_step M a n j ω hA h
        · have he : ω ∉ E ∩ B := fun h' => h h'.1
          unfold W Y
          rw [indicator_of_notMem h,indicator_of_notMem h,indicator_of_notMem he]
          simp
      refine (integral_mono (hI _) (((hI j).const_mul c).add (hy.div_const _)) hs).trans ?_
      change (∫ ω, c * W j ω + Y ω / population n ∂μ) ≤ _
      rw [integral_add ((hI j).const_mul c) (hy.div_const _),integral_const_mul,integral_div,
        hz,zero_div,add_zero]
      refine (mul_le_mul_of_nonneg_left ih hc.le).trans_eq ?_
      unfold c
      rw [← exp_add,Nat.cast_succ]
      congr 1
      ring
  have hu := (mul_meas_ge_le_integral_of_nonneg (ae_of_all μ (hn k)) (hI k)
    (1 / population n)).trans (hey k)
  rw [one_div,inv_mul_le_iff₀ hN] at hu
  refine (measureReal_mono ?_).trans hu
  rintro ω ⟨hg,hl⟩
  change (population n)⁻¹ ≤ W k ω
  rw [← one_div]
  unfold W
  rw [indicator_of_mem (show ω ∈ E from hg)]
  apply div_le_div_of_nonneg_right _ hN.le
  have he : timeLow M a (S.deleted n ω (k+1)) = 1 := ite_eq_left hl
  rw [← he]
  exact Finset.single_le_sum (f := fun i => timeLow M a (S.live n ω k i))
    (fun i _ => timeLow_nonneg M a _) (Finset.mem_univ (victimLabel S n k ω))

end ParticleReview.Shrinking
