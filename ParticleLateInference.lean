module

public import ParticleLateInferenceFit
public import ParticleLateTransferCLT

/-! # Inference from a late approximation on the original Gaussian row

The numerator may be an infinite total. The G3 fit can use a different
late event on the same stream. At a common event the result includes
comparison with the deterministic variance at any diverging time.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {Y : ∀ n, Noise M.toSamplerData n → ℝ}
  {k : EventRule M} {u : ℕ → ℝ}

/-- The limit is independent of the approximation rule. -/
theorem LateApprox.evidence (h : LateApprox (.gaussian M) M.likelihood Y) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, Y n ω ∂runLaw M.toSamplerData n) - M.evidence)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * variance (Y n) (runLaw M.toSamplerData n))
      atTop (𝓝 (lateVariance M)) := by
  obtain ⟨V,_,hv,hl⟩ := h.clt (RefreshSchedule.gaussian_reversible M)
    (EvidenceBounds.likelihood M).meas
    (fun x => (abs_of_pos (M.likelihood_pos x)).trans_le (M.likelihood_le_one x))
  rw [← tendsto_nhds_unique hv (scheduledTotalVariance_tendsto M)]
  exact hl

theorem LateApprox.evidence_lln (h : LateApprox (.gaussian M) M.likelihood Y)
    (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |Y n ω - M.evidence|})
      atTop (𝓝 0) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hp (n) : 0 < population n := by unfold population; positivity
  obtain ⟨_,hb,hv⟩ := h.evidence
  have hμ : Tendsto (fun n => (∫ ω, Y n ω ∂runLaw M.toSamplerData n) - M.evidence)
      atTop (𝓝 0) :=
    (hb.div_atTop (Real.tendsto_sqrt_atTop.comp hN)).congr
      (fun n => mul_div_cancel_left₀ _ (Real.sqrt_pos.mpr (hp n)).ne')
  have hw : Tendsto (fun n => variance (Y n) (runLaw M.toSamplerData n)) atTop (𝓝 0) :=
    (hv.div_atTop hN).congr (fun n => mul_div_cancel_left₀ _ (hp n).ne')
  have hu := ENNReal.tendsto_ofReal (hw.div_const ((ε/2)^2))
  rw [zero_div, ENNReal.ofReal_zero] at hu
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [Metric.tendsto_nhds.mp hμ (ε/2) (half_pos hε)] with n hn
  rw [Real.dist_eq,sub_zero] at hn
  refine le_trans (measure_mono ?_) (meas_ge_le_variance_div_sq (h.2.1 n) (half_pos hε))
  intro ω hω
  change ε ≤ |Y n ω - M.evidence| at hω
  change ε/2 ≤ |Y n ω - ∫ a, Y n a ∂runLaw M.toSamplerData n|
  linarith only [hn,hω,abs_sub_le (Y n ω) (∫ a, Y n a ∂runLaw M.toSamplerData n) M.evidence]

/-- The variance ratio uses the actual row law of the numerator. -/
theorem LateApprox.evidence_ratio (h : LateApprox (.gaussian M) M.likelihood Y)
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(g3EvidenceVariance M n (k n ω) ω / population n) /
        variance (Y n) (runLaw M.toSamplerData n) - 1|}) atTop (𝓝 0) := by
  simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
    (fun n ω => g3EvidenceVariance M n (k n ω) ω) _ (lateVariance_pos M) h.evidence.2.2
    (g3EvidenceVariance_late M hl) ε hε

theorem LateApprox.evidence_pivot (h : LateApprox (.gaussian M) M.likelihood Y)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    TendstoInDistribution (fun n ω => (Y n ω - M.evidence) / g3EvidenceSE M n (k n ω) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hf := EvidenceBounds.likelihood M
  have hmV (n) : Measurable (fun ω => g3EvidenceVariance M n (k n ω) ω) :=
    measurable_g3TotalCov_at_index (.gaussian M) hf.meas hf.meas n (hm n)
  simpa only [g3EvidenceSE,div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
    studentized_gaussian_rows (lateVariance_pos M) h.evidence.1 hmV
      (g3EvidenceVariance_late M hl)

theorem LateApprox.evidence_logPivot (h : LateApprox (.gaussian M) M.likelihood Y)
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    TendstoInDistribution (fun n ω => Y n ω * (Real.log (Y n ω) - Real.log M.evidence) /
      g3EvidenceSE M n (k n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  observed_log_pivot (Z := Y) (S := fun n ω => g3EvidenceSE M n (k n ω) ω)
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl) h.1 h.evidence_lln
    (h.evidence_pivot hm hl)

theorem late_inference_limit
    (h : LateApprox (.gaussian M) M.likelihood (evidenceAt M k))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω) :
    LateEvidenceLimits M k := by
  obtain ⟨hclt,hb,hv⟩ := h.evidence
  refine ⟨hclt,hb.congr (fun n => ?_),hv,g3EvidenceVariance_late M hl⟩
  unfold evidenceError
  rw [integral_const_mul,
    integral_sub ((h.2.1 n).integrable (by norm_num)) (integrable_const _)]
  simp

theorem late_inference
    (h : LateApprox (.gaussian M) M.likelihood (evidenceAt M k))
    (hm : ∀ n, Measurable (k n))
    (hl : ∀ l : ℕ, ∀ᶠ n in atTop, ∀ ω, completed n l ≤ k n ω)
    (hu : Tendsto u atTop atTop) :
    EvidenceLimits M k u :=
  (late_inference_limit h hl).inference hm hu

end ParticleReview.Shrinking
