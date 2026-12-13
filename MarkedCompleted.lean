module

public import CompletedEvidenceComparison

/-! # Exact completed quadrature for signed marks

The point evaluated at each deletion and the live population after replacement
come from the original likelihood sampler. The test changes only the reported sum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set
namespace NestedSampling
variable {d : ℕ}

section
variable (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ)

def markedDeadSum : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * f (deleted M.toSamplerData n ω (i+1))

def g5MarkedDeadSum : ℝ :=
  ∑ i ∈ Finset.range k, remainingWeight n (i+1) / population n * f (deleted M.toSamplerData n ω (i+1))

def markedTotal : ℝ :=
  markedDeadSum M n ω k f + remainingWeight n k * liveMean M.toSamplerData n ω k f

def g5MarkedTotal : ℝ :=
  g5MarkedDeadSum M n ω k f + remainingWeight n k * liveMean M.toSamplerData n ω k f

@[simp] theorem markedTotal_likelihood :
    markedTotal M n ω k M.likelihood = total M.toSamplerData n ω k := rfl

@[simp] theorem markedTotal_zero :
    markedTotal M n ω 0 f = liveMean M.toSamplerData n ω 0 f := by
  simp [markedTotal,markedDeadSum,remainingWeight]

theorem markedDeadSum_eq_g5 :
    markedDeadSum M n ω k f = widthFactor n * g5MarkedDeadSum M n ω k f := by
  rw [markedDeadSum, g5MarkedDeadSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eventWeight_eq_g5 n (i+1) (by omega), mul_assoc]
  rfl

theorem abs_markedDeadSum_le {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |markedDeadSum M n ω k f| ≤ (1 - remainingWeight n k) * B := by
  rw [markedDeadSum, ← sum_eventWeight, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (eventWeight_succ_pos n i)]
  exact mul_le_mul_of_nonneg_left (hb _) (eventWeight_succ_pos n i).le

theorem abs_markedTotal_sub_g5_le {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |markedTotal M n ω k f - g5MarkedTotal M n ω k f| ≤ B / population n := by
  obtain ⟨hf, herr⟩ := widthFactor_relative_bounds n
  have hrel : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hid : g5MarkedDeadSum M n ω k f = (widthFactor n)⁻¹ * markedDeadSum M n ω k f := by
    rw [markedDeadSum_eq_g5, ← mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne', one_mul]
  rw [markedTotal,g5MarkedTotal,add_sub_add_right_eq_sub,hid,← one_sub_mul,abs_mul,abs_of_nonneg hrel]
  exact (mul_le_mul herr ((abs_markedDeadSum_le M n ω k f hb).trans
    (mul_le_of_le_one_left hB (sub_le_self _ (exp_pos _).le))) (abs_nonneg _) (hrel.trans herr)).trans_eq
      (by ring)
end

/-- The second summation-by-parts identity of G5.53, including k=0.
The post-deletion weight w_j/N in the G5 sum is essential to this exact formula. -/
theorem g5MarkedTotal_eq_weighted_record (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (k : ℕ) :
    g5MarkedTotal M n ω k f =
      remainingWeight n k * recordMean M n ω k f +
        ∑ j ∈ Finset.range k, eventWeight n (j+1) *
          (recordMean M n ω j f - liveMean M.toSamplerData n ω j f) := by
  have hN : 0 < population n := by unfold population; positivity
  induction k with
  | zero => simp [g5MarkedTotal,g5MarkedDeadSum,recordMean,liveMean,live]
  | succ k ih =>
    have h := population_mul_liveMean_succ_sub M.toSamplerData n ω k f
    have hstep :
        liveMean M.toSamplerData n ω (k+1) f - liveMean M.toSamplerData n ω k f =
          (f (birth M.toSamplerData n ω (k+1)) -
            f (deleted M.toSamplerData n ω (k+1))) / population n := by
      rw [eq_div_iff hN.ne',mul_comm]; exact h
    simp only [g5MarkedTotal, g5MarkedDeadSum, Finset.sum_range_succ,recordMean_succ,
      eventWeight, Nat.add_sub_cancel] at ih ⊢
    change _ + (remainingWeight n (k+1) / population n) * f _ +
      remainingWeight n (k+1) * liveMean M.toSamplerData n ω (k+1) f = _
    linear_combination ih + remainingWeight n (k+1) * hstep

/-- The first G5.53 identity retains the initial live mean and uses the
newborn at j+1 with the live mean immediately before that replacement. -/
theorem g5MarkedTotal_eq_initial_add_birth_sum (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    (k : ℕ) :
    g5MarkedTotal M n ω k f =
      liveMean M.toSamplerData n ω 0 f +
        ∑ j ∈ Finset.range k, remainingWeight n (j+1) / population n *
          (f (birth M.toSamplerData n ω (j+1)) -
            widthFactor n * liveMean M.toSamplerData n ω j f) := by
  rw [g5MarkedTotal_eq_weighted_record]
  induction k with
  | zero => simp [remainingWeight,recordMean,liveMean,live]
  | succ k ih =>
    rw [Finset.sum_range_succ,Finset.sum_range_succ,recordMean_succ]
    have hw : remainingWeight n k - remainingWeight n (k+1) =
        widthFactor n * (remainingWeight n (k+1) / population n) :=
      eventWeight_eq_g5 n (k+1) (by omega)
    simp only [eventWeight,Nat.add_sub_cancel] at ih ⊢
    linear_combination ih - liveMean M.toSamplerData n ω k f * hw

/-- G5.53 at every physical time in completed-record coordinates. The last
term restores the post-replacement live weight at the actual last grid point. -/
theorem g5MarkedTotal_eq_completed_projection (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    g5MarkedTotal M n ω k f =
      r t * recordMean M n ω k f +
      (∫ s in 0..t, r s * (recordMean M n ω (completed n s) f -
        liveMean M.toSamplerData n ω (completed n s) f)) +
      (remainingWeight n k - r t) * liveMean M.toSamplerData n ω k f := by
  dsimp only
  rw [g5MarkedTotal_eq_weighted_record, (weighted_integral_completed_step n (fun j =>
    recordMean M n ω j f - liveMean M.toSamplerData n ω j f) ht).2]
  ring

private theorem continuous_weight : Continuous r := continuous_exp.comp continuous_neg

/-- The deterministic completed projection is constant for every bounded Borel mark. -/
theorem marked_fluid_projection (M : Model d) {f : Point d → ℝ}
    (hmeas : Measurable f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    IntervalIntegrable (fun s => r s * (fluidRecordMean M s f - fluidLiveMean M s f)) volume 0 t ∧
    (∫ x, f x ∂M.prior) = r t * fluidRecordMean M t f +
      ∫ s in 0..t, r s * (fluidRecordMean M s f - fluidLiveMean M s f) := by
  let μ := fun s => fluidLiveMean M s f
  let ν := fun s => (∫ x, f x ∂M.prior) + ∫ v in 0..s, μ v
  have hm : Continuous μ := continuous_fluidLiveMean_borel M hmeas hb
  have hν (s) : HasDerivAt ν (μ s) s := by
    simpa only [zero_add] using (intervalIntegral.integral_hasDerivAt_right (hm.intervalIntegrable 0 s)
      hm.aestronglyMeasurable.stronglyMeasurableAtFilter hm.continuousAt).const_add (∫ x, f x ∂M.prior)
  have hr (s) : HasDerivAt r (-r s) s := by
    change HasDerivAt (fun u : ℝ => exp (-u)) (-exp (-s)) s
    simpa using ((hasDerivAt_id s).neg.exp)
  have hνeq (s) (hs : 0 ≤ s) : fluidRecordMean M s f = ν s := by
    rw [fluidRecordMean_eq_prior_add_inflow M hs hmeas hb]
    simp only [fluidLiveMean_replacementTest M _ hmeas hb]
    rfl
  have he (s) : HasDerivAt (fun v => -(r v * ν v)) (r s * (ν s - μ s)) s := by
    convert ((hr s).mul (hν s)).neg using 1
    ring
  have hi := (continuous_weight.mul ((continuous_iff_continuousAt.mpr (fun s => (hν s).continuousAt)).sub hm)).intervalIntegrable (μ := volume) 0 t
  have hI := intervalIntegral.integral_eq_sub_of_hasDerivAt (a := 0) (b := t) (fun x _ => he x) hi
  constructor
  · apply (intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mpr
    exact ((intervalIntegrable_iff_integrableOn_Ioo_of_le ht).mp hi).congr_fun
      (fun s hs => by rw [hνeq _ hs.1.le]; rfl) measurableSet_Ioo
  rw [hνeq _ ht,intervalIntegral.integral_congr_Ioo_of_le ht
    (g := fun s => r s * (ν s - μ s)) (fun s hs => by rw [hνeq s hs.1.le]),hI]
  simp [ν,r]


end NestedSampling
