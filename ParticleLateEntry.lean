module

public import ParticleLateRank
public import ParticleE2Acceptance
public import ParticleUncappedCopy
import MetropolisBirth
import BirthMartingale

/-! # Discovering a rare peak on the original Gaussian row

Until the first visit, every possible survivor is outside the region.
The all-rejection atom of its walk cannot contribute. Charge the birth
to its last accepted proposal, then sum the conditional bounds. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem new_visit_prediction :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ {n : ℕ} (X : Label n → Point d) (o : OrderCode n),
      (∀ i, r b ≤ M.mass (X i)) →
      survivorBirthMean M.toSamplerData X o (rankMark M (r b)) ≤ C * r b := by
  obtain ⟨C,hC,h⟩ := rareProposal_bound M
  refine ⟨M.T * C,by positivity,?_⟩
  intro b hb n X o hX
  let f := rankMark M (r b)
  have hf : Measurable f := rankMark_measurable M (r b)
  have hfb (y) : f y ∈ Icc (0:ℝ) 1 := by unfold f rankMark cutTest; split <;> simp
  have hf0 (y) (hy : r b ≤ M.mass y) : f y = 0 := ite_eq_right hy.not_gt
  have hp := h b hb 1 zero_le_one f hf hfb hf0
  let i := victim M.toSamplerData X o
  let s := -Real.log (M.mass (X i))
  have he : r s = M.mass (X i) := by
    unfold s r
    rw [neg_neg,Real.exp_log ((Real.exp_pos _).trans_le (hX i))]
  have hw (j : Label n) :
      walkTest M.toSamplerData (M.likelihood (X i)) f (X j) ≤ M.T * C * r b := by
    rw [walkTest_eq_replacementTest M M.likelihood_lt_iff_mass_lt _ _ hf (rankMark_bound M (r b))]
    have hu := (rareRemainder_iterate M s hf hfb hp M.T (X j)).2
    rw [he,hf0 _ (hX j),mul_zero,sub_zero,one_mul,← mul_assoc] at hu
    exact hu
  apply (div_le_iff₀ (by positivity : 0 < (n:ℝ)+1)).mpr
  exact (Finset.sum_le_sum (s := Finset.univ) fun (j : Fin (n+1)) _ =>
    hw (i.succAbove j)).trans_eq (by simp [mul_comm])

private theorem first_step {n : ℕ} {a C : ℝ} (hC : 0 ≤ C) (k : ℕ)
    (hp : ∀ (X : Label n → Point d) (o : OrderCode n), (∀ i, a ≤ M.mass (X i)) →
      survivorBirthMean M.toSamplerData X o (rankMark M a) ≤ C) :
    (runLaw M.toSamplerData n).real {ω | (∀ i, a ≤ M.mass (live M.toSamplerData n ω k i)) ∧
      M.mass (birth M.toSamplerData n ω (k+1)) < a} ≤ C := by
  let D := M.toSamplerData
  let μ := runLaw D n
  let A := {ω | ∀ i, a ≤ M.mass (live D n ω k i)}
  let E := {ω | M.mass (birth D n ω (k+1)) < a}
  have hA : MeasurableSet[deletionSigma D n k] A := by
    let : MeasurableSpace (Noise D n) := deletionSigma D n k
    unfold A
    rw [Set.ofPred_forall]
    exact MeasurableSet.iInter fun i => measurableSet_le measurable_const
      (M.measurable_mass.comp (measurable_live_deletionHistory D n k).eval)
  have hG := (deletionSigma_le_completed_succ D n k).trans ((completedFiltration D n).le _)
  have hE : MeasurableSet E := measurableSet_lt
    (M.measurable_mass.comp (measurable_birth D n _)) measurable_const
  have hf := rankMark_measurable M a
  have bf := rankMark_bound M a
  have hi := (borelBirthLaw D n k _ hf ⟨1,bf⟩).2.1
  change μ.real (A ∩ E) ≤ C
  rw [← integral_indicator_one ((hG _ hA).inter hE),← Set.indicator_indicator,integral_indicator (hG _ hA)]
  change (∫ ω in A, rankMark M a (birth D n ω (k+1)) ∂μ) ≤ C
  rw [← setIntegral_condExp hG hi hA]
  refine le_trans (integral_mono_ae integrable_condExp.integrableOn
    (integrable_const C) ?_) ?_
  · filter_upwards [ae_restrict_of_ae (condExp_birth D n k _ hf ⟨1,bf⟩),
      ae_restrict_mem (hG _ hA)] with ω he hω
    rw [he]
    exact hp _ _ hω
  · rw [setIntegral_const,smul_eq_mul]
    exact mul_le_of_le_one_left hC ((measureReal_mono (subset_univ A)).trans_eq probReal_univ)

/-- The probability of any strict visit through event k, including
initialization. A change of seed and any number of rejections are allowed. -/
theorem gaussian_peak_visit_bound :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ b : ℝ, 1 ≤ b → ∀ n k : ℕ,
      (runLaw M.toSamplerData n).real {ω | ∃ j ≤ k, ∃ i,
        M.mass (live M.toSamplerData n ω j i) < r b} ≤ (population n + k*C) * r b := by
  obtain ⟨C,hC,h⟩ := new_visit_prediction M
  refine ⟨C,hC,fun b hb n k => ?_⟩
  let D := M.toSamplerData
  let μ := runLaw D n
  have hr : r b ∈ Icc (0:ℝ) 1 := ⟨(Real.exp_pos _).le,Real.exp_le_one_iff.mpr (by linarith)⟩
  induction k with
  | zero =>
    let A := {ω : Noise D n | ∀ i, r b ≤ M.mass (ω.1 i)}
    have hA : MeasurableSet A := by
      unfold A
      rw [Set.ofPred_forall]
      exact MeasurableSet.iInter fun _ => measurableSet_le measurable_const
        (M.measurable_mass.comp measurable_fst.eval)
    apply le_trans (b := μ.real Aᶜ)
    · refine measureReal_mono ?_
      rintro ω ⟨j,hj,i,hi⟩ hω
      rw [Nat.eq_zero_of_le_zero hj,live] at hi
      exact hi.not_ge (hω i)
    rw [probReal_compl_eq_one_sub hA,show μ.real A = _ from no_initial_point_prob M n hr]
    have ht := one_add_mul_le_pow (show -2 ≤ -r b by linarith [hr.2]) (n+2)
    rw [← sub_eq_add_neg] at ht
    push_cast at ht
    simp only [Nat.cast_zero,zero_mul,add_zero,population]
    linarith
  | succ k ih =>
    have he := first_step M (n := n) (mul_nonneg hC hr.1) k (h b hb)
    refine (measureReal_mono ?_).trans ((measureReal_union_le _ _).trans
      ((add_le_add ih he).trans_eq (by push_cast; ring)))
    rintro ω ⟨j,hj,i,hi⟩
    by_cases hw : ∃ m ≤ k, ∃ a, M.mass (live D n ω m a) < r b
    · exact Or.inl hw
    push Not at hw
    have heq : j = k+1 := by
      by_contra hne
      exact hi.not_ge (hw j (by omega) i)
    refine Or.inr ⟨hw k le_rfl,?_⟩
    rw [heq,live] at hi
    simp only [Function.update_apply] at hi
    split at hi
    · exact hi
    · exact (hi.not_ge (hw k le_rfl i)).elim

end ParticleReview.Shrinking
