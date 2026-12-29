module

public import ParticleAdaptiveObservations
public import ParticleAdaptiveRank
public import ParticleRawEvidenceWidths
import MarkedCompleted

/-! # Completed evidence from adaptive records and live means

G5.53–55, with the exact volume differences of the manuscript on every
adaptive stream. The live update enters through the record balance at each
completed index. Only the interpolated record has a fractional birth. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.AdaptiveRule

variable {d m l : ℕ} {M : Model d} (A : AdaptiveRule M)

private theorem live_likelihood_bounds (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.liveMean n ω k M.likelihood ∈ Icc 0 1 := by
  refine ⟨div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity), ?_⟩
  apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
  exact (Finset.sum_le_sum fun _ _ => M.likelihood_le_one _).trans_eq (by simp [Label])

/-- On the unscaled row, the positive corrections for exact widths and for
retaining the last completed live population sum to at most 1/N. -/
theorem evidence_weight_corrections (n : ℕ) (ω : Noise M.toSamplerData n)
    {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    (1 - (widthFactor n)⁻¹) * A.dead n ω k +
      (remainingWeight n k - r t) * A.liveMean n ω k M.likelihood ∈ Icc 0 (1 / population n) := by
  intro k
  have hd : A.dead n ω k ∈ Icc 0 (1 - remainingWeight n k) := by
    unfold dead
    refine ⟨Finset.sum_nonneg fun i _ =>
      mul_nonneg (eventWeight_succ_pos n i).le (M.likelihood_pos _).le, ?_⟩
    rw [← sum_eventWeight]
    exact Finset.sum_le_sum fun i _ =>
      mul_le_of_le_one_right (eventWeight_succ_pos n i).le (M.likelihood_le_one _)
  obtain ⟨hf, he⟩ := widthFactor_relative_bounds n
  have hr : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  have hw := (remainingWeight_sub_r_bounds n ht).1
  have hl := A.live_likelihood_bounds n ω k
  refine ⟨add_nonneg (mul_nonneg hr hd.1) (mul_nonneg hw hl.1), ?_⟩
  apply (add_le_add (mul_le_mul he hd.2 hd.1 (hr.trans he))
    ((mul_le_of_le_one_right hw hl.2).trans (remainingWeight_sub_r_le_relative n t))).trans_eq
  dsimp only [k]
  ring

/-- G5.55 for any real time, including a partial terminal cell. The two
positive weight corrections and the subtracted interpolation error each
lie between zero and 1/N before scaling. -/
theorem evidence_projection_bound (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    let V := fun s => sqrt (population n) *
      (A.liveMean n ω (completed n s) M.likelihood - fluidLiveMean M s M.likelihood)
    let X := fun s => A.centeredRecord n ω s M.likelihood
    let g := fun s => r s * (X s - V s)
    IntervalIntegrable g volume 0 t ∧
    |sqrt (population n) * (A.totalAtIndex n ω (completed n t) - M.evidence) -
      (r t * X t + ∫ s in 0..t, g s)| ≤ 1 / sqrt (population n) := by
  intro V X g
  let N := population n
  let k := completed n t
  let D (i : ℕ) := M.likelihood (A.deleted n ω (i+1))
  let P (j : ℕ) := (∑ i ∈ Finset.range j, D i) / N
  let L (s : ℝ) := A.liveMean n ω (completed n s) M.likelihood
  let B (i : ℕ) := M.likelihood (A.birth n ω (i+1))
  let Δ (s : ℝ) := (N * s - completed n s) * B (completed n s) / N
  let W (s : ℝ) := r s * P (completed n s)
  let J (s : ℝ) := r s * Δ s
  let C (s : ℝ) := r s * (fluidRecordMean M s M.likelihood - fluidLiveMean M s M.likelihood)
  have hp : IntervalIntegrable W volume 0 t := (weighted_integral_completed_step n P ht).1
  have hw : (widthFactor n)⁻¹ * A.dead n ω k = r t * P k + ∫ s in 0..t, W s :=
    exactWidth_cumulative_projection n D ht
  obtain ⟨hj, hj'⟩ := weighted_fractional_birth n B
    (fun _ => ⟨(M.likelihood_pos _).le, M.likelihood_le_one _⟩) ht
  change IntervalIntegrable J volume 0 t at hj
  change r t * Δ t + (∫ s in 0..t, J s) ∈ Icc 0 (1 / N) at hj'
  obtain ⟨hc, hz⟩ := marked_fluid_projection M (f := M.likelihood)
    M.toSamplerData.likelihood_measurable
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x)) ht
  change IntervalIntegrable C volume 0 t at hc
  change M.evidence = r t * fluidRecordMean M t M.likelihood + ∫ s in 0..t, C s at hz
  have hx (s : ℝ) : X s = sqrt N *
      (L s + P (completed n s) + Δ s - fluidRecordMean M s M.likelihood) := by
    simp only [X, centeredRecord, recordAt, A.recordMean_eq_liveMean_add_deleted]
    split_ifs with h
    · simp only [Δ, N, h, zero_mul, zero_div, add_zero]
      rfl
    · rfl
  have hg (s : ℝ) : g s = sqrt N * ((W s + J s) - C s) := by
    simp only [g, hx, V, W, J, C, L, N]
    ring
  let e := (1 - (widthFactor n)⁻¹) * A.dead n ω k + (remainingWeight n k - r t) * L t
  have he : e ∈ Icc 0 (1 / N) := A.evidence_weight_corrections n ω ht
  have hid : sqrt N * (A.totalAtIndex n ω k - M.evidence) -
      (r t * X t + ∫ s in 0..t, g s) =
      sqrt N * (e - (r t * Δ t + ∫ s in 0..t, J s)) := by
    simp only [hg, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (hp.add hj) hc, intervalIntegral.integral_add hp hj, hx, hz]
    change sqrt N * (A.dead n ω k + remainingWeight n k * L t - _) - _ = _
    dsimp only [e, k] at hw ⊢
    linear_combination sqrt N * hw
  constructor
  · rw [funext hg]
    exact ((hp.add hj).sub hc).const_mul _
  rw [hid, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hN : 0 < N := by unfold N population; positivity
  have hdiff : |e - (r t * Δ t + ∫ s in 0..t, J s)| ≤ 1 / N :=
    abs_sub_le_iff.mpr ⟨(sub_le_self _ hj'.1).trans he.2, (sub_le_self _ he.1).trans hj'.2⟩
  apply (mul_le_mul_of_nonneg_left hdiff (sqrt_nonneg _)).trans_eq
  change sqrt N * (1 / N) = 1 / sqrt N
  field_simp
  exact sq_sqrt hN.le

/-- Uniform completed evidence projection for the closed horizon. -/
theorem evidence_projection (H : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (t : ClockInterval H),
      let V := fun s => sqrt (population n) *
        (A.liveMean n ω (completed n s) M.likelihood - fluidLiveMean M s M.likelihood)
      let X := fun s => A.centeredRecord n ω s M.likelihood
      let g := fun s => r s * (X s - V s)
      IntervalIntegrable g volume 0 t ∧
      |sqrt (population n) * (A.totalAtIndex n ω (completed n t) - M.evidence) -
        (r t * X t + ∫ s in (0:ℝ)..(t:ℝ), g s)| ≤ C / sqrt (population n) :=
  ⟨1, zero_le_one, fun n ω t => A.evidence_projection_bound n ω t.2.1⟩

section Parts
variable (F : Tests M m l) (n : ℕ) (ω : Noise M.toSamplerData n)

/-- The remainder retains the actual grid weight at the post-replacement
live mean. Its difference from the continuous weight is nonnegative. -/
theorem remainder_projection_error (t : ℝ) :
    A.extended F n ω t (.inr .remainder) - r t * A.scaled F n ω t (.live F.likelihoodIndex) =
      sqrt (population n) * (remainingWeight n (completed n t) - r t) *
        A.liveMean n ω (completed n t) M.likelihood := by
  simp only [extended, scaled, centre, observe, F.likelihood_eq, remainder,
    fluidLiveMean, remainderCentre]
  field_simp [show r t ≠ 0 from (exp_pos _).ne']
  ring

theorem remainder_projection_bounds {t : ℝ} (ht : 0 ≤ t) :
    A.extended F n ω t (.inr .remainder) - r t * A.scaled F n ω t (.live F.likelihoodIndex) ∈
      Icc 0 (1 / sqrt (population n)) := by
  rw [remainder_projection_error]
  obtain ⟨hw, hle⟩ := remainingWeight_sub_r_bounds n ht
  obtain ⟨hm, hm1⟩ := A.live_likelihood_bounds n ω (completed n t)
  have hN : 0 < population n := by unfold population; positivity
  have hpos := mul_nonneg (sqrt_nonneg (population n)) hw
  exact ⟨mul_nonneg hpos hm, calc
    _ ≤ _ := mul_le_of_le_one_right hpos hm1
    _ ≤ sqrt (population n) * (1 / population n) := by gcongr
    _ = _ := by field_simp; exact sq_sqrt hN.le⟩

theorem dead_fluctuation_eq_total_sub_remainder (t : ℝ) :
    A.extended F n ω t (.inr .dead) =
      A.scaled F n ω t .evidence - A.extended F n ω t (.inr .remainder) := by
  simp only [extended, scaled, observe, centre, totalAtIndex, ← deadCentre_add_remainderCentre M t]
  ring

theorem dead_projection_bounds {t : ℝ} (ht : 0 ≤ t) :
    (A.scaled F n ω t .evidence - r t * A.scaled F n ω t (.live F.likelihoodIndex)) -
      A.extended F n ω t (.inr .dead) ∈ Icc 0 (1 / sqrt (population n)) := by
  rw [dead_fluctuation_eq_total_sub_remainder, sub_sub_sub_cancel_left]
  exact A.remainder_projection_bounds F n ω ht

/-- G5.11 at the initial time, with the same likelihood fluctuation for
the record, the live mean, the completed remainder and the total. -/
theorem extended_evidence_zero :
    let X := A.centeredRecord n ω 0 M.likelihood
    A.extended F n ω 0 (.inr .dead) = 0 ∧
    A.extended F n ω 0 (.inr .remainder) = X ∧
    A.extended F n ω 0 (.inr .total) = X ∧
    A.scaled F n ω 0 (.live F.likelihoodIndex) = X := by
  have hd : deadCentre M 0 = 0 := by
    simpa [remainderCentre_zero] using deadCentre_add_remainderCentre M 0
  have hr : fluidRecordMean M 0 M.likelihood = M.evidence := by
    simpa [r, Model.evidence] using (marked_fluid_projection M (f := M.likelihood)
      M.toSamplerData.likelihood_measurable
      (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
      (t := 0) le_rfl).2.symm
  have hl : fluidLiveMean M 0 M.likelihood = M.evidence := by
    change remainderCentre M 0 / r 0 = _
    simp [remainderCentre_zero, r]
  simp [extended, scaled, centre, observe, totalAtIndex, dead, remainder, remainingWeight,
    completed, F.likelihood_eq, centeredRecord, recordAt, recordMean, hd, hr, hl, remainderCentre_zero]

end Parts
end ParticleReview.AdaptiveRule
