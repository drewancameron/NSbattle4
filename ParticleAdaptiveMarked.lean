module

public import ParticleRawEvidenceProjection
public import MarkedCompletedApproximation
import ParticleRawLiveMoments
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Completed signed totals on any adaptive row

G5.53–55 with the manuscript's exact deletion widths. The mark changes the
reported total only. All live copies after the last replacement contribute,
and only the interpolated record uses the next birth. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.AdaptiveRule

variable {d m l : ℕ} {M : Model d} (A : AdaptiveRule M)

def markedDeadSum (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  ∑ i ∈ Finset.range k, eventWeight n (i+1) * f (A.deleted n ω (i+1))

def markedTotal (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) (f : Point d → ℝ) : ℝ :=
  A.markedDeadSum n ω k f + remainingWeight n k * A.liveMean n ω k f

@[simp] theorem markedTotal_likelihood (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    A.markedTotal n ω k M.likelihood = A.totalAtIndex n ω k := rfl

@[simp] theorem markedTotal_zero (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) :
    A.markedTotal n ω 0 f = A.liveMean n ω 0 f := by
  simp [markedTotal, markedDeadSum, remainingWeight]

theorem measurable_markedTotal (n k : ℕ) {f : Point d → ℝ} (hf : Measurable f) :
    Measurable (fun ω => A.markedTotal n ω k f) := by
  unfold markedTotal markedDeadSum
  exact (Finset.measurable_sum _ fun i _ =>
    (hf.comp (A.measurable_deleted n (i+1))).const_mul _).add
    ((A.measurable_liveMean n k hf).const_mul _)

def markedFluctuation (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (A.markedTotal n ω (completed n t) f - ∫ x, f x ∂M.prior)

theorem markedFluctuation_likelihood (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    A.markedFluctuation n ω t M.likelihood = A.scaled F n ω t .evidence := rfl

def markedLiveFluctuation (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (A.liveMean n ω (completed n t) f - fluidLiveMean M t f)

theorem abs_markedDeadSum_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    |A.markedDeadSum n ω k f| ≤ (1 - remainingWeight n k) * U := by
  rw [markedDeadSum, ← sum_eventWeight, Finset.sum_mul]
  apply (Finset.abs_sum_le_sum_abs _ _).trans
  apply Finset.sum_le_sum
  intro i _
  rw [abs_mul, abs_of_pos (eventWeight_succ_pos n i)]
  exact mul_le_mul_of_nonneg_left (hu _) (eventWeight_succ_pos n i).le

theorem abs_liveMean_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    |A.liveMean n ω k f| ≤ U := by
  rw [liveMean, abs_div, abs_of_pos (by positivity : 0 < (n:ℝ)+2), div_le_iff₀ (by positivity)]
  exact (Finset.abs_sum_le_sum_abs _ _).trans
    ((Finset.sum_le_sum (fun i _ => hu _)).trans_eq (by simp [Label, mul_comm]))

theorem abs_markedTotal_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) :
    |A.markedTotal n ω k f| ≤ U := by
  have hw : 0 < remainingWeight n k := exp_pos _
  unfold markedTotal
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_of_pos hw]
  exact (add_le_add (A.abs_markedDeadSum_le n ω k hu)
    (mul_le_mul_of_nonneg_left (A.abs_liveMean_le n ω k hu) hw.le)).trans_eq (by ring)

/-- The two weight corrections share one mesh budget, since the deletion
widths and the completed live weight have total mass one. -/
theorem marked_weight_corrections (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} {U : ℝ} (hu : ∀ x, |f x| ≤ U) {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    |(1 - (widthFactor n)⁻¹) * A.markedDeadSum n ω k f +
      (remainingWeight n k - r t) * A.liveMean n ω k f| ≤ U / population n := by
  intro k
  have hU := (abs_nonneg _).trans (hu 0)
  obtain ⟨hf, he⟩ := widthFactor_relative_bounds n
  have hr : 0 ≤ 1 - (widthFactor n)⁻¹ := sub_nonneg.mpr (inv_le_one_of_one_le₀ hf)
  have hw := (remainingWeight_sub_r_bounds n ht).1
  apply (abs_add_le ..).trans
  rw [abs_mul, abs_mul, abs_of_nonneg hr, abs_of_nonneg hw]
  apply (add_le_add (mul_le_mul he (A.abs_markedDeadSum_le n ω k hu) (abs_nonneg _) (hr.trans he))
    ((mul_le_mul_of_nonneg_left (A.abs_liveMean_le n ω k hu) hw).trans
      (mul_le_mul_of_nonneg_right (remainingWeight_sub_r_le_relative n t) hU))).trans_eq
  dsimp only [k]
  ring

/-- Signed fractional births have total error at most one mesh times the
mark bound. This includes the endpoint term and the whole integral. -/
theorem weighted_fractional_birth_signed (n : ℕ) (B : ℕ → ℝ) {U : ℝ} (hu : ∀ j, |B j| ≤ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let Δ (s : ℝ) := (population n * s - completed n s) * B (completed n s) / population n
    IntervalIntegrable (fun s => r s * Δ s) volume 0 t ∧
    |r t * Δ t + (∫ s in 0..t, r s * Δ s)| ≤ U / population n := by
  intro Δ
  have hN : 0 < population n := by unfold population; positivity
  have hU := (abs_nonneg _).trans (hu 0)
  have hr : Continuous r := continuous_exp.comp continuous_neg
  have hmj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hm : Measurable Δ :=
    (((measurable_const.mul measurable_id).sub
      ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmj)).mul
      ((measurable_of_countable B).comp hmj)).div_const _
  have hb (s : ℝ) (hs : 0 ≤ s) : |r s * Δ s| ≤ r s * (U / population n) := by
    have hθ : 0 ≤ population n * s - completed n s :=
      sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs))
    dsimp only [Δ]
    rw [abs_mul, abs_of_pos (show 0 < r s from exp_pos _), abs_div, abs_mul,
      abs_of_nonneg hθ, abs_of_pos hN]
    apply mul_le_mul_of_nonneg_left _ (exp_pos _).le
    exact div_le_div_of_nonneg_right
      ((mul_le_of_le_one_left (abs_nonneg _) (Nat.self_sub_floor_lt_one _).le).trans (hu _)) hN.le
  have hi : IntervalIntegrable (fun s => r s * Δ s) volume 0 t := by
    apply (intervalIntegrable_iff_integrableOn_Ioc_of_le ht).mpr
    have : IsFiniteMeasure (volume.restrict (Ioc 0 t)) := isFiniteMeasure_restrict.mpr (by simp)
    apply Integrable.of_bound (hr.measurable.mul hm).aestronglyMeasurable (U / population n)
    filter_upwards [ae_restrict_mem (μ := volume) (s := Ioc 0 t) measurableSet_Ioc] with s hs
    exact (hb s hs.1.le).trans (mul_le_of_le_one_left (by positivity)
      (exp_le_one_iff.mpr (neg_nonpos.mpr hs.1.le)))
  refine ⟨hi, (abs_add_le ..).trans ?_⟩
  have hmono := intervalIntegral.integral_mono_on ht hi.abs
    ((hr.mul_const (U / population n)).intervalIntegrable _ _) (fun s hs => hb s hs.1)
  apply (add_le_add (hb t ht) ((intervalIntegral.abs_integral_le_integral_abs ht).trans hmono)).trans_eq
  have hw : (∫ s in 0..t, r s) = 1 - r t := by
    simp [r, intervalIntegral.integral_comp_neg, integral_exp]
  rw [intervalIntegral.integral_mul_const, hw]
  ring

/-- G5.55 for a bounded measurable signed mark, uniformly over all
nonnegative real times. The exact widths and completed remainder cost
at most U/N before scaling, as does the interpolated birth. -/
theorem marked_completed_projection (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let g (s : ℝ) := r s * (A.centeredRecord n ω s f - A.markedLiveFluctuation n ω s f)
    IntervalIntegrable g volume 0 t ∧
      |A.markedFluctuation n ω t f - (r t * A.centeredRecord n ω t f + ∫ s in 0..t, g s)| ≤
        2 * U / sqrt (population n) := by
  intro g
  let N := population n
  let k := completed n t
  let D (i : ℕ) := f (A.deleted n ω (i+1))
  let P (j : ℕ) := (∑ i ∈ Finset.range j, D i) / N
  let L (s : ℝ) := A.liveMean n ω (completed n s) f
  let B (i : ℕ) := f (A.birth n ω (i+1))
  let Δ (s : ℝ) := (N * s - completed n s) * B (completed n s) / N
  let W (s : ℝ) := r s * P (completed n s)
  let J (s : ℝ) := r s * Δ s
  let C (s : ℝ) := r s * (fluidRecordMean M s f - fluidLiveMean M s f)
  have hp : IntervalIntegrable W volume 0 t := (weighted_integral_completed_step n P ht).1
  have hw : (widthFactor n)⁻¹ * A.markedDeadSum n ω k f = r t * P k + ∫ s in 0..t, W s :=
    exactWidth_cumulative_projection n D ht
  obtain ⟨hj, hj'⟩ := weighted_fractional_birth_signed n B (fun _ => hu _) ht
  change IntervalIntegrable J volume 0 t at hj
  change |r t * Δ t + (∫ s in 0..t, J s)| ≤ U / N at hj'
  obtain ⟨hc, hz⟩ := marked_fluid_projection M hf hu ht
  change IntervalIntegrable C volume 0 t at hc
  change (∫ x, f x ∂M.prior) = r t * fluidRecordMean M t f + ∫ s in 0..t, C s at hz
  have hx (s : ℝ) : A.centeredRecord n ω s f = sqrt N *
      (L s + P (completed n s) + Δ s - fluidRecordMean M s f) := by
    simp only [centeredRecord, recordAt, A.recordMean_eq_liveMean_add_deleted]
    split_ifs with h
    · simp only [Δ, N, h, zero_mul, zero_div, add_zero]
      rfl
    · rfl
  have hg (s : ℝ) : g s = sqrt N * ((W s + J s) - C s) := by
    simp only [g, hx, markedLiveFluctuation, W, J, C, L, N]
    ring
  let e := (1 - (widthFactor n)⁻¹) * A.markedDeadSum n ω k f + (remainingWeight n k - r t) * L t
  have he : |e| ≤ U / N := A.marked_weight_corrections n ω hu ht
  have hid : sqrt N * (A.markedTotal n ω k f - (∫ x, f x ∂M.prior)) -
      (r t * A.centeredRecord n ω t f + ∫ s in 0..t, g s) =
      sqrt N * (e - (r t * Δ t + ∫ s in 0..t, J s)) := by
    simp only [hg, intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (hp.add hj) hc, intervalIntegral.integral_add hp hj, hx, hz]
    change sqrt N * (A.markedDeadSum n ω k f + remainingWeight n k * L t - _) - _ = _
    dsimp only [e, k] at hw ⊢
    linear_combination sqrt N * hw
  constructor
  · rw [funext hg]
    exact ((hp.add hj).sub hc).const_mul _
  rw [markedFluctuation, hid, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
  have hN : 0 < N := by unfold N population; positivity
  apply (mul_le_mul_of_nonneg_left ((abs_sub ..).trans (add_le_add he hj')) (sqrt_nonneg N)).trans_eq
  change sqrt N * (U / N + U / N) = 2 * U / sqrt N
  field_simp
  ring_nf
  rw [sq_sqrt hN.le]
  ring

theorem markedProjection_bound {H : ℝ} (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (w : LimitPaths H (Coord m l))
    (i : Fin m) (j : Fin l) (hj : F.record i = F.base j)
    {U : ℝ} (hu : ∀ x, |F.base j x| ≤ U) {E : ℝ}
    (hx : ∀ s : ClockInterval H, |A.scaled F n ω s (.record i) - w s (.record i)| ≤ E)
    (hv : ∀ s : ClockInterval H, |A.scaled F n ω s (.live j) - w s (.live j)| ≤ E)
    (t : ClockInterval H) :
    |A.markedFluctuation n ω t (F.record i) - markedProjectionPath hH i j w t| ≤
      2 * U / sqrt (population n) + (1 + 2*H) * E := by
  have hx' (s : ClockInterval H) : |A.centeredRecord n ω s (F.base j) - w s (.record i)| ≤ E := by
    rw [← hj]
    exact hx s
  obtain ⟨hi,hb⟩ := A.marked_completed_projection n ω (F.continuous_base j).measurable hu t.2.1
  rw [hj]
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hb (abs_sub_evidenceProjectionPath_le hH
    (markedCoordPath (.record i) w,markedCoordPath (.live j) w)
    (fun s => A.centeredRecord n ω s (F.base j))
    (fun s => A.markedLiveFluctuation n ω s (F.base j)) hx' hv t hi)).trans_eq
  ring

end ParticleReview.AdaptiveRule
