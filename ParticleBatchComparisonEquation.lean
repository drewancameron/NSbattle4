module

public import ParticleBatchResidual

/-! # Comparing the record polygon and completed backward response

G2T.54 on a two-death row. Both equations use the same initial cloud
and completed births. A partial cell contributes its fraction of a
single paired innovation to the discrepancy. The residual limit here
assumes the fixed-mark local convergence proved in ParticleBatchLocalDrift. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview.Batch
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

def recordComparisonError (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) :=
  polygon S n ω t f - backwardNoise S t f n ω

def recordComparisonResidual (n : ℕ) (ω : Noise M n) (t : ℝ) (f : Point d → ℝ) :=
  cellFraction n t * innovation S n (completed n t) f ω / Real.sqrt (population (n+1)) +
    integratedRecordResidual S n ω t f

theorem recordComparisonError_eq (n : ℕ) (ω : Noise M n) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    recordComparisonError S n ω t f = recordComparisonResidual S n ω t f +
      ∫ s in 0..t, recordComparisonError S n ω s (refreshBackwardGenerator M S.moves s f) := by
  obtain ⟨hd,ed⟩ := polygon_equation S n ω ht f
  obtain ⟨hy,ey⟩ := backwardNoise_eq_initial_add_completed_add_integral S n ω ht hf hb
  obtain ⟨hm,B,hb'⟩ := driftResidualIntegrand_regular S n t hf hb
  have hr : IntervalIntegrable (fun s => driftResidualIntegrand S n f s ω) volume 0 t := by
    rw [intervalIntegrable_iff_integrableOn_Ioo_of_le ht]
    refine Integrable.of_bound (aemeasurable_restrict_of_measurable_subtype measurableSet_Ioo
      (hm.comp (measurable_id.prodMk (measurable_const (a := ω))))).aestronglyMeasurable B ?_
    filter_upwards [ae_restrict_mem (μ := volume) measurableSet_Ioo] with s hs
    exact hb' s hs ω
  have hp : IntervalIntegrable (fun s => polygon S n ω s
      (refreshBackwardGenerator M S.moves s f)) volume 0 t := by
    simpa only [driftResidualIntegrand, sub_sub_cancel] using hd.sub hr
  rw [recordComparisonError, recordComparisonResidual, integratedRecordResidual,
    ed, ey, centeredRecord_zero]
  simp only [driftResidualIntegrand, recordComparisonError,
    intervalIntegral.integral_sub hd hp, intervalIntegral.integral_sub hp hy]
  ring

theorem recordComparisonResidual_tendsto_of_local (hrev : S.Reversible) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C)
    (hlocal : LocalDriftConvergence S t f) :
    Tendsto (fun n => lpNorm (fun ω => recordComparisonResidual S n ω t f) 2 (runLaw M n))
      atTop (𝓝 0) := by
  have hi := (integratedRecordResidual_tendsto_of_local S hrev ht hf hb hlocal).2
  have hz := (Real.tendsto_sqrt_atTop.comp population_tendsto).const_div_atTop (4*C)
  apply squeeze_zero (fun _ => lpNorm_nonneg) _ (by simpa using hz.add hi)
  intro n
  let j := completed n t
  let E (ω) := cellFraction n t * innovation S n j f ω / Real.sqrt (population (n+1))
  let B := 4*C / Real.sqrt (population (n+1))
  have hm : Measurable E :=
    ((measurable_innovation S n j ⟨hf,C,hb⟩).const_mul _).div_const _
  have he (ω) : |E ω| ≤ B := by
    unfold E
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul,
      abs_of_nonneg (cellFraction_mem n ht).1]
    apply div_le_div_of_nonneg_right _ (Real.sqrt_nonneg _)
    exact (mul_le_of_le_one_left (abs_nonneg _) (cellFraction_mem n ht).2.le).trans
      (abs_innovation_le S n j hb ω)
  have hE : MemLp E 2 (runLaw M n) :=
    .of_bound hm.aestronglyMeasurable B (ae_of_all _ he)
  have hB : 0 ≤ B := by have := (abs_nonneg _).trans (hb 0); unfold B; positivity
  apply (lpNorm_add_le hE (g := fun ω => integratedRecordResidual S n ω t f) (by norm_num)).trans
  exact add_le_add ((lpNorm_mono_real (memLp_const B) he).trans_eq
    (by simp [Real.norm_eq_abs,abs_of_nonneg hB]; rfl)) le_rfl

end ParticleReview.Batch
