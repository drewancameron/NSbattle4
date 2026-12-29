module

public import ParticleClearance
public import RefreshMovingModulus
public import RefreshObservations
import MovingCutTimeModulus

/-! # Population limits for a strict unit cut under reversible moves

The fixed record at time b with test frozen at r b and the moving cut
of one coincide on every run. Clearance and survival are capped at H,
with b strictly below the cap. The variances use the actual row means. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
namespace ParticleReview
variable {d m l : ℕ} {M : Model d} (S : RefreshSchedule M) {b H : ℝ}

/-- A deterministic strict mass test, including the fractional birth. -/
theorem strictUnitRecord_variance (hrev : S.Reversible) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance (fun ω => S.recordAt n ω b f)
      (runLaw M.toSamplerData n)) atTop (𝓝 (refreshXiCov M S.moves b f b f)) := by
  intro f
  obtain ⟨hm,hf⟩ := movingCut_test_bound M measurable_const
    (fun _ : Point d => show |(1:ℝ)| ≤ 1 by norm_num) (r b)
  let q : Report d b := Report.record ⟨b,hb,le_rfl⟩ f hm ⟨1,hf⟩
  let Q := fun _ : Fin 1 => q
  have h : Tendsto _ _ (𝓝 (reportCov S Q 0 0)) := statistic_covariance S hrev q q
  rw [reportCov_record_threshold S Q 0 0 (by intro h; cases h) (by intro h; cases h)] at h
  change Tendsto (fun n => population n * variance (statistic S q n) (runLaw M.toSamplerData n))
    atTop (𝓝 (refreshXiCov M S.moves b f b f))
  apply h.congr
  intro n
  rw [covariance_self (statistic_memLp_two S hrev q n).aestronglyMeasurable.aemeasurable]

/-- The unscaled moving-cut observation in any scheduled test family. -/
theorem strictUnitCut_variance (hrev : S.Reversible) (hb : 0 ≤ b)
    (F : RefreshTests M S.moves m l) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance
      (fun ω => S.observation F n ω b (.cut F.oneIndex)) (runLaw M.toSamplerData n))
      atTop (𝓝 (refreshXiCov M S.moves b f b f)) := by
  simp only [RefreshSchedule.observation,F.one_eq]
  exact strictUnitRecord_variance S hrev hb

/-- The centered moving cut already includes the square root of the population. -/
theorem movingUnitCut_variance (hrev : S.Reversible) (t : ClockInterval H) :
    let f := cutTest M (r t) (fun _ => 1)
    Tendsto (fun n => variance (fun ω => S.movingCutRecord n (fun _ => 1) ω t)
      (runLaw M.toSamplerData n)) atTop (𝓝 (refreshXiCov M S.moves t f t f)) := by
  intro f
  apply (strictUnitRecord_variance S hrev t.2.1).congr
  intro n
  obtain ⟨hm,hf⟩ := movingCut_test_bound M measurable_const
    (fun _ : Point d => show |(1:ℝ)| ≤ 1 by norm_num) (r t)
  let q := Report.record t f hm ⟨1,hf⟩
  have hi : MemLp (fun ω => S.recordAt n ω t f) 2 (runLaw M.toSamplerData n) :=
    statistic_memLp_two S hrev q n
  have hv : MemLp (fun ω => S.movingCutRecord n (fun _ => 1) ω t) 2 (runLaw M.toSamplerData n) :=
    (hi.sub (memLp_const (fluidRecordMean M t f))).const_mul _
  have hN : 0 ≤ population n := by unfold population; positivity
  rw [← covariance_self hi.aestronglyMeasurable.aemeasurable,
    ← covariance_self hv.aestronglyMeasurable.aemeasurable]
  simp only [RefreshSchedule.movingCutRecord,RefreshSchedule.centeredRecord,
    covariance_const_mul_left,covariance_const_mul_right,
    ← mul_assoc,Real.mul_self_sqrt hN]
  rw [covariance_sub_const_left (hi.integrable (by norm_num)),
    covariance_sub_const_right (hi.integrable (by norm_num))]

theorem strictHitTime_variance (hrev : S.Reversible) (hb : b ∈ Ico 0 H) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance (hitTime S H b n) (runLaw M.toSamplerData n))
      atTop (𝓝 (refreshXiCov M S.moves b f b f)) := by
  apply (hitTime_covariance S hrev hb hb).congr
  intro n
  have hm : Measurable (hitTime S H b n) := (measurable_of_countable
    (f := fun k : ℕ => (k:ℝ) / population n)).comp (measurable_hit S H b n)
  rw [covariance_self hm.aemeasurable]

theorem strictSurvival_variance (hrev : S.Reversible) (hb : b ∈ Ico 0 H) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance (survival S H b n) (runLaw M.toSamplerData n))
      atTop (𝓝 ((r b)^2 * refreshXiCov M S.moves b f b f)) := by
  have h := survival_covariance S hrev hb hb
  rw [← sq] at h
  apply h.congr
  intro n
  have hm : Measurable (survival S H b n) :=
    (measurable_of_countable (f := fun k : ℕ => (1 - 1/population n)^k)).comp
      (measurable_hit S H b n)
  rw [covariance_self hm.aemeasurable]

end ParticleReview
