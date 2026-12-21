module

public import ParticleTotalStep
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Signed quadrature on scheduled rows in record and live coordinates

The pathwise argument of MarkedCompleted and MarkedCompletedApproximation
uses the population balance, including the last incomplete event cell.
No transition probabilities or reversibility are needed. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

section
variable (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ)

private def markedDeadSum : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * f (S.deleted n ω (i+1))

private def g5MarkedDeadSum : ℝ :=
  ∑ i ∈ Finset.range k, remainingWeight n (i+1) / population n * f (S.deleted n ω (i+1))

private def g5MarkedTotal : ℝ :=
  g5MarkedDeadSum S n ω k f + remainingWeight n k * S.liveMean n ω k f

private theorem markedDeadSum_eq_g5 :
    markedDeadSum S n ω k f = widthFactor n * g5MarkedDeadSum S n ω k f := by
  rw [markedDeadSum, g5MarkedDeadSum, Finset.mul_sum]
  apply Finset.sum_congr rfl
  intro i _
  rw [eventWeight_eq_g5 n (i+1) (by omega), mul_assoc]
  rfl

private theorem abs_markedDeadSum_le {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |markedDeadSum S n ω k f| ≤ (1 - remainingWeight n k) * B := by
  rw [markedDeadSum, ← sum_eventWeight, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul,abs_of_pos (eventWeight_succ_pos n i)]
  exact mul_le_mul_of_nonneg_left (hb _) (eventWeight_succ_pos n i).le

private theorem abs_markedTotal_sub_g5_le {B : ℝ} (hb : ∀ x, |f x| ≤ B) :
    |gridTotal S f n ω k - g5MarkedTotal S n ω k f| ≤ B / population n := by
  obtain ⟨hf, herr⟩ := widthFactor_relative_bounds n
  have hrel : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hid : g5MarkedDeadSum S n ω k f = (widthFactor n)⁻¹ * markedDeadSum S n ω k f := by
    rw [markedDeadSum_eq_g5, ← mul_assoc, inv_mul_cancel₀ (zero_lt_one.trans_le hf).ne', one_mul]
  change |markedDeadSum S n ω k f + remainingWeight n k * S.liveMean n ω k f - _| ≤ _
  rw [g5MarkedTotal,add_sub_add_right_eq_sub,hid,← one_sub_mul,abs_mul,abs_of_nonneg hrel]
  exact (mul_le_mul herr ((abs_markedDeadSum_le S n ω k f hb).trans
    (mul_le_of_le_one_left hB (sub_le_self _ (exp_pos _).le))) (abs_nonneg _) (hrel.trans herr)).trans_eq
      (by ring)
end

/-- The second summation-by-parts identity of G5.53, including k=0.
The post-deletion weight w_j/N in the G5 sum is essential to this exact formula. -/
private theorem g5MarkedTotal_eq_weighted_record (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (k : ℕ) :
    g5MarkedTotal S n ω k f =
      remainingWeight n k * S.recordMean n ω k f +
        ∑ j ∈ Finset.range k, eventWeight n (j+1) *
          (S.recordMean n ω j f - S.liveMean n ω j f) := by
  have hN : 0 < population n := by unfold population; positivity
  induction k with
  | zero => simp [g5MarkedTotal,g5MarkedDeadSum,RefreshSchedule.recordMean]
  | succ k ih =>
    have h := S.population_mul_liveMean_succ_sub n ω k f
    have hstep :
        S.liveMean n ω (k+1) f - S.liveMean n ω k f =
          (f (S.birth n ω (k+1)) -
            f (S.deleted n ω (k+1))) / population n := by
      rw [eq_div_iff hN.ne',mul_comm]; exact h
    simp only [g5MarkedTotal, g5MarkedDeadSum, Finset.sum_range_succ,S.recordMean_succ,
      eventWeight, Nat.add_sub_cancel] at ih ⊢
    change _ + (remainingWeight n (k+1) / population n) * f _ +
      remainingWeight n (k+1) * S.liveMean n ω (k+1) f = _
    linear_combination ih + remainingWeight n (k+1) * hstep

/-- G5.53 at every physical time in completed-record coordinates. The last
term restores the post-replacement live weight at the actual last grid point. -/
private theorem g5MarkedTotal_eq_completed_projection (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    g5MarkedTotal S n ω k f =
      r t * S.recordMean n ω k f +
      (∫ s in 0..t, r s * (S.recordMean n ω (completed n s) f -
        S.liveMean n ω (completed n s) f)) +
      (remainingWeight n k - r t) * S.liveMean n ω k f := by
  dsimp only
  rw [g5MarkedTotal_eq_weighted_record, (weighted_integral_completed_step n (fun j =>
    S.recordMean n ω j f - S.liveMean n ω j f) ht).2]
  ring

def totalFluctuation (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (totalAt S t f n ω - ∫ x, f x ∂M.prior)

def markedLiveFluctuation (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (S.liveMean n ω (completed n t) f - fluidLiveMean M t f)

private theorem continuous_weight : Continuous r := continuous_exp.comp continuous_neg

private theorem integral_weight (a b : ℝ) : (∫ s in a..b, r s) = r a - r b := by
  change (∫ s in a..b, exp (-s)) = _
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  rfl

private def fractionalMark (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (s : ℝ) : ℝ :=
  (population n*s - completed n s) * f (S.birth n ω (completed n s+1))/population n

private theorem recordAt_mark_eq (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (s : ℝ) :
    S.recordAt n ω s f = S.recordMean n ω (completed n s) f + fractionalMark S n ω f s := by
  simp only [RefreshSchedule.recordAt,fractionalMark]
  split_ifs with h
  · simp [h]
  · rfl

private theorem fractionalMark_bounds (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) : |fractionalMark S n ω f s| ≤ B / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hθ : 0 ≤ population n*s - completed n s := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs))
  have hθ' : population n*s - completed n s ≤ 1 := by unfold completed; linarith only [Nat.lt_floor_add_one (population n*s)]
  rw [fractionalMark,abs_div,abs_mul,abs_of_nonneg hθ,abs_of_pos hN]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hθ').trans (hb _)) hN.le

private theorem weighted_fractionalMark (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    let Δ := fractionalMark S n ω f
    IntervalIntegrable (fun s => r s * Δ s) volume 0 t ∧
    |r t * Δ t + (∫ s in 0..t, r s * Δ s)| ≤ B / population n := by
  intro Δ
  have hN : 0 < population n := by unfold population; positivity
  have hmj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hm : Measurable Δ := (((measurable_const.mul measurable_id).sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmj)).mul
    ((measurable_of_countable (fun j => f (S.birth n ω (j+1)))).comp hmj)).div_const _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hbound (s) (hs : 0 ≤ s) : |r s * Δ s| ≤ r s * (B / population n) := by
    rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (fractionalMark_bounds S n ω f hb hs) (exp_pos _).le
  have hi : IntervalIntegrable (fun s => r s * Δ s) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
    apply Integrable.of_bound (continuous_weight.measurable.mul hm).aestronglyMeasurable (B/population n)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    exact (hbound s hs.1.le).trans (mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)))
  refine ⟨hi,(abs_add_le ..).trans ?_⟩
  have hu := intervalIntegral.integral_mono_on ht hi.abs
    ((continuous_weight.mul_const (B/population n)).intervalIntegrable _ _)
    (fun s hs => hbound s hs.1)
  apply (add_le_add (hbound t ht) ((intervalIntegral.abs_integral_le_integral_abs ht).trans hu)).trans_eq
  rw [intervalIntegral.integral_mul_const,integral_weight,show r 0 = 1 by simp [r]]
  ring

/-- Signed G5.55, retaining the interpolated birth and the completed live remainder.
The three terms cost B/N each before scaling, uniformly over the full clock. -/
theorem marked_completed_projection (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let g (s : ℝ) := r s * (S.centeredRecord n ω s f - markedLiveFluctuation S n ω s f)
    IntervalIntegrable g volume 0 t ∧
      |totalFluctuation S n ω t f - (r t * S.centeredRecord n ω t f + ∫ s in 0..t, g s)| ≤
        3 * U / sqrt (population n) := by
  intro g
  let N := population n
  let k := completed n t
  let w := remainingWeight n k
  let R (s : ℝ) := S.recordMean n ω (completed n s) f
  let L (s : ℝ) := S.liveMean n ω (completed n s) f
  let Δ := fractionalMark S n ω f
  let A (s : ℝ) := r s * (R s - L s)
  let B (s : ℝ) := r s * Δ s
  let C (s : ℝ) := r s * (fluidRecordMean M s f - fluidLiveMean M s f)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have ha : IntervalIntegrable A volume 0 t := (weighted_integral_completed_step n (fun j =>
    S.recordMean n ω j f - S.liveMean n ω j f) ht).1
  obtain ⟨hb,hbnd⟩ := weighted_fractionalMark S n ω f hu ht
  obtain ⟨hc,hcenter⟩ := marked_fluid_projection M hf hu ht
  change IntervalIntegrable B volume 0 t at hb
  change IntervalIntegrable C volume 0 t at hc
  have he (s : ℝ) : r s * (S.centeredRecord n ω s f - markedLiveFluctuation S n ω s f) =
      sqrt N * ((A s+B s)-C s) := by
    simp only [RefreshSchedule.centeredRecord,markedLiveFluctuation,recordAt_mark_eq]
    dsimp [N,A,B,C,R,L,Δ]; ring
  have hid : totalFluctuation S n ω t f - (r t * S.centeredRecord n ω t f + ∫ s in 0..t, g s) =
      sqrt N * ((gridTotal S f n ω k - g5MarkedTotal S n ω k f) +
        (w-r t)*L t - (r t*Δ t + ∫ s in 0..t, B s)) := by
    simp only [g,he,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (ha.add hb) hc,intervalIntegral.integral_add ha hb]
    change sqrt N * (gridTotal S f n ω k - (∫ x, f x ∂M.prior)) -
      (r t * (sqrt N * (S.recordAt n ω t f - fluidRecordMean M t f)) + _) = _
    rw [recordAt_mark_eq]
    have hg := g5MarkedTotal_eq_completed_projection S n ω f ht
    change g5MarkedTotal S n ω k f = r t * R t + (∫ s in 0..t, A s) + (w-r t)*L t at hg
    change (∫ x, f x ∂M.prior) = r t * fluidRecordMean M t f + ∫ s in 0..t, C s at hcenter
    rw [hg,hcenter]
    change _ = sqrt N * ((gridTotal S f n ω k - _) + _ - (r t * fractionalMark S n ω f t + _))
    dsimp only [R,Δ,B]; ring

  have htotal := abs_markedTotal_sub_g5_le S n ω k f hu
  have hw := remainingWeight_sub_r_bounds n ht
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hlive : |L t| ≤ U := by
    dsimp only [L,RefreshSchedule.liveMean]
    rw [abs_div,abs_of_pos (by positivity : 0 < (n:ℝ)+2),div_le_iff₀ (by positivity)]
    exact (Finset.abs_sum_le_sum_abs _ _).trans
      ((Finset.sum_le_sum (fun i _ => hu _)).trans_eq (by simp [Label,mul_comm]))
  have hlast : |(w-r t)*L t| ≤ U / N := by
    rw [abs_mul,abs_of_nonneg hw.1]
    exact (mul_le_mul hw.2 hlive (abs_nonneg _) (by positivity)).trans_eq (by dsimp only [N]; ring)
  change |r t * Δ t + (∫ s in 0..t, B s)| ≤ U / N at hbnd
  constructor
  · simp only [g,he]
    exact ((ha.add hb).sub hc).const_mul _
  rw [hid,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
  apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans
    (add_le_add ((abs_add_le ..).trans (add_le_add htotal hlast)) hbnd)) (sqrt_nonneg N)).trans_eq
  change sqrt N * (U / N + U / N + U / N) = 3 * U / sqrt N
  field_simp
  ring_nf
  rw [sq_sqrt hN.le]
  ring

end ParticleReview
