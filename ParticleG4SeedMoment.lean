module

public import ParticleG4Moments

/-! # G4. Historical envelope of the chosen reset family

The envelope also counts pre-reset increments assigned by slot. At k+1
the draw excludes the victim's slot and includes tied survivors.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Envelope through k for the seed of event k+1. Before reset it counts
previous draws of the slot, plus one. -/
def resetSeedSize (n b k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  resetRecordCount S n b k (resetFamily S n ω b k (parentLabel S n k ω)) ω

private theorem measurable_resetSizeAt (n b k : ℕ)
    {m : MeasurableSpace (Noise M.toSamplerData n)}
    (hle : completedFiltration M.toSamplerData n k ≤ m)
    {a : Noise M.toSamplerData n → Label n} (ha : Measurable[m] a) :
    Measurable[m] (fun ω => resetRecordCount S n b k (a ω) ω) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := m
  have hD : Measurable[m] (fun ω i => resetRecordCount S n b k i ω) :=
    Measurable.of_eval fun i => (measurable_resetRecordCount S n b k i).mono hle le_rfl
  exact (measurable_from_prod_countable_left (f := fun x : (Label n → ℝ) × Label n =>
    x.1 x.2) measurable_pi_apply).comp (hD.prodMk ha)

theorem measurable_resetSeedSize (n b k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (resetSeedSize S n b k) := by
  have hle := (completedFiltration M.toSamplerData n).mono k.le_succ
  exact measurable_resetSizeAt S n b k hle
    ((measurable_of_countable (fun x : (Label n → Label n) × Label n => x.1 x.2)).comp
      (((measurable_resetFamily S n b k).mono hle le_rfl).prodMk (measurable_parentLabel S n k)))

theorem integrable_resetSeedSize_pow (n b k p : ℕ) :
    Integrable (fun ω => resetSeedSize S n b k ω ^ p) (runLaw M.toSamplerData n) := by
  have hm := (measurable_resetSeedSize S n b k).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl
  apply Integrable.of_bound (hm.pow_const p).aestronglyMeasurable ((1+k:ℝ)^p)
  refine ae_of_all _ fun ω => ?_
  have h : resetSeedSize S n b k ω ∈ Icc 1 (1+k:ℝ) := resetRecordCount_bounds S n b k _ ω
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans h.1) p)]
  exact pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 p

/-- Under the deletion history the weights are the exact survivor counts. -/
theorem condExp_resetSeedSize_pow (n b k p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => resetSeedSize S n b k ω ^ p |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] fun ω =>
      (∑ a, resetSurvivorCount S n b k a ω * resetRecordCount S n b k a ω ^ p) / (n+1:ℝ) := by
  let F := fun ω j => resetRecordCount S n b k (resetSurvivorFamily S n b k ω j) ω ^ p
  have hF : Measurable[deletionSigma M.toSamplerData n k] F := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
    exact Measurable.of_eval fun j => (measurable_resetSizeAt S n b k
      (completed_le_deletionSigma M.toSamplerData n k)
      ((measurable_pi_apply j).comp (measurable_resetSurvivorFamily S n b k))).pow_const p
  have hB (ω j) : |F ω j| ≤ (1+k:ℝ)^p := by
    obtain ⟨hl,hu⟩ := resetRecordCount_bounds S n b k (resetSurvivorFamily S n b k ω j) ω
    dsimp [F]
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) p)]
    exact pow_le_pow_left₀ (zero_le_one.trans hl) hu p
  refine (condExp_seedCode M n k F hF hB).trans ?_
  refine ae_of_all _ fun ω => ?_
  simp only [resetSurvivorCount,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Label n)))]
  simp [ite_mul,F]

/-- The square in the pair recursion costs one extra family moment. -/
theorem condExp_resetSeedSize_pow_le (n b k p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => resetSeedSize S n b k ω ^ p |
      deletionSigma M.toSamplerData n k] ≤ᵐ[runLaw M.toSamplerData n] fun ω =>
      (∑ a, resetRecordCount S n b k a ω ^ (p+1)) / (n+1:ℝ) := by
  filter_upwards [condExp_resetSeedSize_pow S n b k p] with ω hω
  rw [hω]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right
    ((resetSurvivorCount_le_live S n b k a ω).trans (resetLiveCount_le_record S n b k a ω))
    (pow_nonneg (zero_le_one.trans (resetRecordCount_bounds S n b k a ω).1) p)

/-- Uniform over events up to H, with the pre-event count at k. -/
theorem resetSeedSize_moments {H : ℝ} (hH : 0 ≤ H) (n b k p : ℕ) (hk : k ≤ completed n H) :
    (∫ ω, resetSeedSize S n b k ω ^ p ∂runLaw M.toSamplerData n) ≤
      2 * Real.exp (2*H*(2^(p+1)-1)) := by
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hi (a : Label n) (_ : a ∈ Finset.univ) := integrable_resetRecordCount_pow S n b k a (p+1)
  rw [← integral_condExp hG]
  apply (integral_mono_ae integrable_condExp ((integrable_finsetSum _ hi).div_const _)
    (condExp_resetSeedSize_pow_le S n b k p)).trans
  rw [integral_div,integral_finsetSum _ hi]
  have hM (a : Label n) :
      (∫ ω, resetRecordCount S n b k a ω ^ (p+1) ∂runLaw M.toSamplerData n) ≤
        Real.exp (2*H*(2^(p+1)-1)) := by
    apply le_trans _ (resetRecordCount_moments S hH (p+1) n b a)
    apply integral_mono (hi a (Finset.mem_univ _)) (integrable_resetRecordCount_pow S n b _ a _)
    intro ω
    apply pow_le_pow_left₀ (zero_le_one.trans (resetRecordCount_bounds S n b k a ω).1)
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun j _ _ => (resetIncrement_bounds S n b j a ω).1))
  rw [div_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hM a)).trans
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos (2*H*(2^(p+1)-1))).le]

end ParticleReview
