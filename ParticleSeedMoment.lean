module

public import ParticleFamilyMoments

/-! # G1, Step 3. Historical size of the chosen seed family

The family is sampled by drawing a surviving label. We count its founder
and previous births, excluding the newborn of the current event.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- Historical count through k events of the seed family at event k+1. -/
def seedFamilySize (n k : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  familyRecordCount S n k (family S n ω k (parentLabel S n k ω)) ω

private theorem measurable_familySizeAt (n k : ℕ)
    {m : MeasurableSpace (Noise M.toSamplerData n)}
    (hle : completedFiltration M.toSamplerData n k ≤ m)
    {a : Noise M.toSamplerData n → Label n} (ha : Measurable[m] a) :
    Measurable[m] (fun ω => familyRecordCount S n k (a ω) ω) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := m
  have hD : Measurable[m] (fun ω i => familyRecordCount S n k i ω) :=
    Measurable.of_eval fun i => (measurable_familyRecordCount S n k i).mono hle le_rfl
  exact (measurable_from_prod_countable_left (f := fun x : (Label n → ℝ) × Label n =>
    x.1 x.2) measurable_pi_apply).comp (hD.prodMk ha)

theorem measurable_seedFamilySize (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (seedFamilySize S n k) := by
  have hle := (completedFiltration M.toSamplerData n).mono k.le_succ
  exact measurable_familySizeAt S n k hle
    ((measurable_of_countable (fun x : (Label n → Label n) × Label n => x.1 x.2)).comp
      (((measurable_family S n k).mono hle le_rfl).prodMk (measurable_parentLabel S n k)))

theorem integrable_seedFamilySize_pow (n k p : ℕ) :
    Integrable (fun ω => seedFamilySize S n k ω ^ p) (runLaw M.toSamplerData n) := by
  have hm := (measurable_seedFamilySize S n k).mono
    ((completedFiltration M.toSamplerData n).le _) le_rfl
  apply Integrable.of_bound (hm.pow_const p).aestronglyMeasurable ((1+k:ℝ)^p)
  refine ae_of_all _ fun ω => ?_
  have h : seedFamilySize S n k ω ∈ Icc 1 (1+k:ℝ) := familyRecordCount_bounds S n k _ ω
  rw [Real.norm_of_nonneg (pow_nonneg (zero_le_one.trans h.1) p)]
  exact pow_le_pow_left₀ (zero_le_one.trans h.1) h.2 p

/-- Under the deletion history the weights are the exact survivor counts. -/
theorem condExp_seedFamilySize_pow (n k p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => seedFamilySize S n k ω ^ p |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] fun ω =>
      (∑ a, familySurvivorCount S n k a ω * familyRecordCount S n k a ω ^ p) / (n+1:ℝ) := by
  let F := fun ω j => familyRecordCount S n k (survivorFamily S n k ω j) ω ^ p
  have hF : Measurable[deletionSigma M.toSamplerData n k] F := by
    let : MeasurableSpace (Noise M.toSamplerData n) := deletionSigma M.toSamplerData n k
    exact Measurable.of_eval fun j => (measurable_familySizeAt S n k
      (completed_le_deletionSigma M.toSamplerData n k)
      ((measurable_pi_apply j).comp (measurable_survivorFamily S n k))).pow_const p
  have hB (ω j) : |F ω j| ≤ (1+k:ℝ)^p := by
    obtain ⟨hl,hu⟩ := familyRecordCount_bounds S n k (survivorFamily S n k ω j) ω
    dsimp [F]
    rw [abs_of_nonneg (pow_nonneg (zero_le_one.trans hl) p)]
    exact pow_le_pow_left₀ (zero_le_one.trans hl) hu p
  refine (condExp_seedCode M n k F hF hB).trans ?_
  refine ae_of_all _ fun ω => ?_
  simp only [familySurvivorCount,Finset.sum_mul]
  rw [Finset.sum_comm (s := (Finset.univ : Finset (Label n)))]
  simp [ite_mul,F]

/-- The square in the pair recursion costs one extra family moment. -/
theorem condExp_seedFamilySize_pow_le (n k p : ℕ) :
    (runLaw M.toSamplerData n)[fun ω => seedFamilySize S n k ω ^ p |
      deletionSigma M.toSamplerData n k] ≤ᵐ[runLaw M.toSamplerData n] fun ω =>
      (∑ a, familyRecordCount S n k a ω ^ (p+1)) / (n+1:ℝ) := by
  filter_upwards [condExp_seedFamilySize_pow S n k p] with ω hω
  rw [hω]
  apply div_le_div_of_nonneg_right _ (by positivity)
  refine Finset.sum_le_sum fun a _ => ?_
  rw [pow_succ']
  exact mul_le_mul_of_nonneg_right
    ((familySurvivorCount_le_live S n k a ω).trans (familyLiveCount_le_record S n k a ω))
    (pow_nonneg (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) p)

/-- Uniform over events up to H, with the pre-event count at k. -/
theorem seedFamilySize_moments {H : ℝ} (hH : 0 ≤ H) (n k p : ℕ) (hk : k ≤ completed n H) :
    (∫ ω, seedFamilySize S n k ω ^ p ∂runLaw M.toSamplerData n) ≤
      2 * Real.exp (2*H*(2^(p+1)-1)) := by
  have hG := (deletionSigma_le_completed_succ M.toSamplerData n k).trans
    ((completedFiltration M.toSamplerData n).le _)
  have hi (a : Label n) (_ : a ∈ Finset.univ) := integrable_familyRecordCount_pow S n k a (p+1)
  rw [← integral_condExp hG]
  apply (integral_mono_ae integrable_condExp ((integrable_finsetSum _ hi).div_const _)
    (condExp_seedFamilySize_pow_le S n k p)).trans
  rw [integral_div,integral_finsetSum _ hi]
  have hM (a : Label n) :
      (∫ ω, familyRecordCount S n k a ω ^ (p+1) ∂runLaw M.toSamplerData n) ≤
        Real.exp (2*H*(2^(p+1)-1)) := by
    apply le_trans _ (familyRecordCount_moments S hH (p+1) n a)
    apply integral_mono (hi a (Finset.mem_univ _)) (integrable_familyRecordCount_pow S n _ a _)
    intro ω
    apply pow_le_pow_left₀ (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1)
    exact add_le_add le_rfl (Finset.sum_le_sum_of_subset_of_nonneg
      (Finset.range_mono hk) (fun j _ _ => (familyIncrement_bounds S n j a ω).1))
  rw [div_le_iff₀ (by positivity)]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => hM a)).trans
  simp only [Finset.sum_const,Finset.card_univ,Label,Fintype.card_fin,nsmul_eq_mul]
  push_cast
  nlinarith [mul_nonneg (Nat.cast_nonneg (α := ℝ) n) (Real.exp_pos (2*H*(2^(p+1)-1))).le]

end ParticleReview
