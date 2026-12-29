module

public import ParticleGrowingResidual

/-! # Comparing the record polygon and completed backward response

G2T.54 on the growing-batch row. Both equations use the same initial cloud
and completed births. A partial cell contributes its fraction of a
single batch innovation to the discrepancy. The residual limit here
assumes fixed-mark local convergence. ParticleGrowingLocalDrift supplies
it when K = O(√N). -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Growing
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

def recordComparisonError (k : Width n) (ω : Noise M k) (t : ℝ) (f : Point d → ℝ) :=
  polygon S k ω t f - backwardNoise S t f k ω

def recordComparisonResidual (k : Width n) (ω : Noise M k) (t : ℝ) (f : Point d → ℝ) :=
  cellFraction k t * batchInnovation S k (completed k t) f ω / Real.sqrt (population n) +
    integratedRecordResidual S k ω t f

theorem recordComparisonError_eq (k : Width n) (ω : Noise M k) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    recordComparisonError S k ω t f = recordComparisonResidual S k ω t f +
      ∫ s in 0..t, recordComparisonError S k ω s (refreshBackwardGenerator M S.moves s f) := by
  obtain ⟨hd,ed⟩ := polygon_equation S k ω ht f
  obtain ⟨hy,ey⟩ := backwardNoise_eq_initial_add_completed_add_integral S k ω ht hf hb
  obtain ⟨hm,B,hb'⟩ := driftResidualIntegrand_regular S k t hf hb
  have hr : IntervalIntegrable (fun s => driftResidualIntegrand S k f s ω) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    refine Integrable.of_bound (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact hb' s hs ω
  have hp : IntervalIntegrable (fun s => polygon S k ω s
      (refreshBackwardGenerator M S.moves s f)) volume 0 t := by
    simpa only [driftResidualIntegrand, sub_sub_cancel] using hd.sub hr
  rw [recordComparisonError, recordComparisonResidual, integratedRecordResidual,
    ed, ey, centeredRecord_zero]
  simp only [driftResidualIntegrand, recordComparisonError,
    intervalIntegral.integral_sub hd hp, intervalIntegral.integral_sub hp hy]
  ring

theorem Wide.recordComparisonResidual_tendsto_of_local (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0))
    (hrev : S.Reversible) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K t f) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual S (K n) ω t f) 2 (runLaw M (K n)))
      atTop (𝓝 0) := by
  have hi := (Wide.integratedRecordResidual_tendsto_of_local S K hp hrev ht hf hb hlocal).2
  obtain ⟨hm,hz⟩ := Wide.fractionalInnovation_tendsto S K hp ht hf hb
  refine squeeze_zero (fun _ => lpNorm_nonneg) (fun n => ?_) (by simpa only [add_zero] using hz.add hi)
  exact lpNorm_add_le (hm n) (g := fun ω => integratedRecordResidual S (K n) ω t f) (by norm_num)

theorem recordComparisonResidual_tendsto_of_local (K : ∀ n, Width n)
    (hw : Tendsto (fun n => (width (K n) : ℝ) / Real.sqrt (population n)) atTop (𝓝 0))
    (hrev : S.Reversible) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S K t f) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual S (K n) ω t f) 2 (runLaw M (K n)))
      atTop (𝓝 0) :=
  Wide.recordComparisonResidual_tendsto_of_local S K (fraction_tendsto K hw) hrev ht hf hb hlocal

end ParticleReview.Growing
