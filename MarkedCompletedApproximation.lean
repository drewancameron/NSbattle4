module

public import MarkedCompleted
public import FullObservationApproximation
import Mathlib.Analysis.SpecialFunctions.Integrals.Basic

/-! # Uniform completed projection for signed totals (G5.54–55) -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

theorem measurable_markedTotal (M : Model d) (n k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) : Measurable (fun ω => markedTotal M n ω k f) := by
  unfold markedTotal markedDeadSum
  exact (Finset.measurable_sum _ fun i _ =>
    (hf.comp (measurable_deleted M.toSamplerData n (i+1))).const_mul _).add
    ((measurable_liveMean M.toSamplerData n k hf).const_mul _)

def markedFluctuation (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (markedTotal M n ω (completed n t) f - ∫ x, f x ∂M.prior)

theorem markedFluctuation_likelihood (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    markedFluctuation M n ω t M.likelihood = fluctuation M F n ω t .evidence := rfl

def markedLiveFluctuation (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ)
    (f : Point d → ℝ) : ℝ :=
  sqrt (population n) * (liveMean M.toSamplerData n ω (completed n t) f - fluidLiveMean M t f)

private theorem continuous_weight : Continuous r := continuous_exp.comp continuous_neg

private theorem integral_weight (a b : ℝ) : (∫ s in a..b, r s) = r a - r b := by
  change (∫ s in a..b, exp (-s)) = _
  rw [intervalIntegral.integral_comp_neg,integral_exp]
  rfl

private def fractionalMark (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (s : ℝ) : ℝ :=
  (population n*s - completed n s) * f (birth M.toSamplerData n ω (completed n s+1))/population n

private theorem recordAt_mark_eq (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ) (s : ℝ) :
    recordAt M n ω s f = recordMean M n ω (completed n s) f + fractionalMark M n ω f s := by
  simp only [recordAt,fractionalMark]
  split_ifs with h
  · simp [h]
  · rfl

private theorem fractionalMark_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {s : ℝ} (hs : 0 ≤ s) : |fractionalMark M n ω f s| ≤ B / population n := by
  have hN : 0 < population n := by unfold population; positivity
  have hθ : 0 ≤ population n*s - completed n s := sub_nonneg.mpr (Nat.floor_le (mul_nonneg hN.le hs))
  have hθ' : population n*s - completed n s ≤ 1 := by unfold completed; linarith only [Nat.lt_floor_add_one (population n*s)]
  rw [fractionalMark,abs_div,abs_mul,abs_of_nonneg hθ,abs_of_pos hN]
  exact div_le_div_of_nonneg_right
    ((mul_le_of_le_one_left (abs_nonneg _) hθ').trans (hb _)) hN.le

private theorem weighted_fractionalMark (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (f : Point d → ℝ)
    {B : ℝ} (hb : ∀ x, |f x| ≤ B) {t : ℝ} (ht : 0 ≤ t) :
    let Δ := fractionalMark M n ω f
    IntervalIntegrable (fun s => r s * Δ s) volume 0 t ∧
    |r t * Δ t + (∫ s in 0..t, r s * Δ s)| ≤ B / population n := by
  intro Δ
  have hN : 0 < population n := by unfold population; positivity
  have hmj : Measurable (completed n) := (measurable_const.mul measurable_id).nat_floor
  have hm : Measurable Δ := (((measurable_const.mul measurable_id).sub ((measurable_of_countable (Nat.cast : ℕ → ℝ)).comp hmj)).mul
    ((measurable_of_countable (fun j => f (birth M.toSamplerData n ω (j+1)))).comp hmj)).div_const _
  have hB : 0 ≤ B := (abs_nonneg _).trans (hb 0)
  have hbound (s) (hs : 0 ≤ s) : |r s * Δ s| ≤ r s * (B / population n) := by
    rw [abs_mul,abs_of_pos (show 0 < r s from exp_pos _)]
    exact mul_le_mul_of_nonneg_left (fractionalMark_bounds M n ω f hb hs) (exp_pos _).le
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
theorem marked_completed_projection (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n)
    {f : Point d → ℝ} (hf : Measurable f) {U : ℝ} (hu : ∀ x, |f x| ≤ U)
    {t : ℝ} (ht : 0 ≤ t) :
    let g (s : ℝ) := r s * (centeredRecord M n ω s f - markedLiveFluctuation M n ω s f)
    IntervalIntegrable g volume 0 t ∧
      |markedFluctuation M n ω t f - (r t * centeredRecord M n ω t f + ∫ s in 0..t, g s)| ≤
        3 * U / sqrt (population n) := by
  intro g
  let N := population n
  let k := completed n t
  let w := remainingWeight n k
  let D := M.toSamplerData
  let R (s : ℝ) := recordMean M n ω (completed n s) f
  let L (s : ℝ) := liveMean D n ω (completed n s) f
  let Δ := fractionalMark M n ω f
  let A (s : ℝ) := r s * (R s - L s)
  let B (s : ℝ) := r s * Δ s
  let C (s : ℝ) := r s * (fluidRecordMean M s f - fluidLiveMean M s f)
  have hN : 0 < N := by dsimp [N,population]; positivity
  have ha : IntervalIntegrable A volume 0 t := (weighted_integral_completed_step n (fun j =>
    recordMean M n ω j f - liveMean D n ω j f) ht).1
  obtain ⟨hb,hbnd⟩ := weighted_fractionalMark M n ω f hu ht
  obtain ⟨hc,hcenter⟩ := marked_fluid_projection M hf hu ht
  change IntervalIntegrable B volume 0 t at hb
  change IntervalIntegrable C volume 0 t at hc
  have he (s : ℝ) : r s * (centeredRecord M n ω s f - markedLiveFluctuation M n ω s f) =
      sqrt N * ((A s+B s)-C s) := by
    simp only [centeredRecord,markedLiveFluctuation,recordAt_mark_eq]
    dsimp [N,A,B,C,R,L,Δ,D]; ring
  have hid : markedFluctuation M n ω t f - (r t * centeredRecord M n ω t f + ∫ s in 0..t, g s) =
      sqrt N * ((markedTotal M n ω k f - g5MarkedTotal M n ω k f) +
        (w-r t)*L t - (r t*Δ t + ∫ s in 0..t, B s)) := by
    simp only [g,he,intervalIntegral.integral_const_mul]
    rw [intervalIntegral.integral_sub (ha.add hb) hc,intervalIntegral.integral_add ha hb]
    change sqrt N * (markedTotal M n ω k f - (∫ x, f x ∂M.prior)) -
      (r t * (sqrt N * (recordAt M n ω t f - fluidRecordMean M t f)) + _) = _
    rw [recordAt_mark_eq]
    have hg := g5MarkedTotal_eq_completed_projection M n ω f ht
    change g5MarkedTotal M n ω k f = r t * R t + (∫ s in 0..t, A s) + (w-r t)*L t at hg
    change (∫ x, f x ∂M.prior) = r t * fluidRecordMean M t f + ∫ s in 0..t, C s at hcenter
    rw [hg,hcenter]
    change _ = sqrt N * ((markedTotal M n ω k f - _) + _ - (r t * fractionalMark M n ω f t + _))
    dsimp only [R,Δ,B]; ring

  have htotal := abs_markedTotal_sub_g5_le M n ω k f hu
  have hw := remainingWeight_sub_r_bounds n ht
  have hU : 0 ≤ U := (abs_nonneg _).trans (hu 0)
  have hlive : |L t| ≤ U := by
    dsimp only [L,liveMean]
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

def markedCoordPath (c : Coord m l) :
    LimitPaths H (Coord m l) →L[ℝ] C(ClockInterval H, ℝ) where
  toFun w := ⟨fun t => w t c,(continuous_apply _).comp w.continuous⟩
  map_add' _ _ := rfl
  map_smul' _ _ := rfl
  cont := ContinuousMap.continuous_of_continuous_uncurry _ ((continuous_apply c).comp continuous_eval)

/-- Read a fixed record and the live coordinate for the same mark from
the common Gaussian source, retaining the signed cross-covariances. -/
def markedProjectionPath (hH : 0 ≤ H) (i : Fin m) (j : Fin l) :
    LimitPaths H (Coord m l) →L[ℝ] C(ClockInterval H, ℝ) :=
  (evidenceProjectionPath hH).comp
    ((markedCoordPath (.record i)).prod (markedCoordPath (.live j)))

theorem markedProjection_bound (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (w : LimitPaths H (Coord m l))
    (i : Fin m) (j : Fin l) (hj : F.record i = F.base j)
    {U : ℝ} (hu : ∀ x, |F.base j x| ≤ U) {E : ℝ}
    (hx : ∀ s : ClockInterval H, |fluctuation M F n ω s (.record i) - w s (.record i)| ≤ E)
    (hv : ∀ s : ClockInterval H, |fluctuation M F n ω s (.live j) - w s (.live j)| ≤ E)
    (t : ClockInterval H) :
    |markedFluctuation M n ω t (F.record i) - markedProjectionPath hH i j w t| ≤
      3 * U / sqrt (population n) + (1 + 2*H) * E := by
  have hx' (s : ClockInterval H) : |centeredRecord M n ω s (F.base j) - w s (.record i)| ≤ E := by
    rw [← hj]
    exact hx s
  obtain ⟨hi,hb⟩ := marked_completed_projection M n ω (F.continuous_base j).measurable hu t.2.1
  rw [hj]
  apply (abs_sub_le _ _ _).trans
  apply (add_le_add hb (abs_sub_evidenceProjectionPath_le hH
    (markedCoordPath (.record i) w,markedCoordPath (.live j) w)
    (fun s => centeredRecord M n ω s (F.base j))
    (fun s => markedLiveFluctuation M n ω s (F.base j)) hx' hv t hi)).trans_eq
  ring

end NestedSampling
