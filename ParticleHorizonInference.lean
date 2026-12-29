module

public import ParticleHorizonEvidence

/-! # Evidence and G3 inference at a moving deterministic reference time

The reference variance is evaluated separately on each row. The fitted
variance uses the same event and stream as the reported total. Division
by a zero fitted standard error gives zero.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The law includes initialization, the actual scaled variance and the
observed G3 fit. The local theorem below uses a finite limiting time.
The growing range is obtained later in `growingEvidence`. -/
structure EvidenceLimits (k : EventRule M) (u : ℕ → ℝ) : Prop where
  bias : Tendsto (fun n => ∫ ω, evidenceError M k n ω ∂runLaw M.toSamplerData n) atTop (𝓝 0)
  variance : Tendsto (fun n => population n * ProbabilityTheory.variance (evidenceAt M k n)
    (runLaw M.toSamplerData n) - evidenceAsymptoticVariance M (u n)) atTop (𝓝 0)
  scale : Tendsto (fun n => population n * ProbabilityTheory.variance (evidenceAt M k n)
    (runLaw M.toSamplerData n) / evidenceAsymptoticVariance M (u n)) atTop (𝓝 1)
  ratio : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
    ε ≤ |(g3EvidenceVariance M n (k n ω) ω / population n) /
      ProbabilityTheory.variance (evidenceAt M k n) (runLaw M.toSamplerData n) - 1|})
    atTop (𝓝 0)
  clt : TendstoInDistribution (fun n ω =>
    evidenceError M k n ω / Real.sqrt (evidenceAsymptoticVariance M (u n)))
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)
  pivot : TendstoInDistribution (fun n ω =>
    (evidenceAt M k n ω - M.evidence) / g3EvidenceSE M n (k n ω) ω)
    atTop id (runLaw M.toSamplerData) (gaussianReal 0 1)

variable {M} {k : EventRule M} {u : ℕ → ℝ} {t D : ℝ}

/-- The delta method uses the observed total for the log standard error. -/
theorem EvidenceLimits.logPivot (h : EvidenceLimits M k u) (hm : ∀ n, Measurable (k n)) :
    TendstoInDistribution (fun n ω => evidenceAt M k n ω *
      (Real.log (evidenceAt M k n ω) - Real.log M.evidence) /
        g3EvidenceSE M n (k n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  observed_log_pivot (Z := evidenceAt M k) (S := fun n ω => g3EvidenceSE M n (k n ω) ω)
    (remainderCentre_zero M ▸ remainderCentre_pos M le_rfl) (measurable_evidenceAt hm)
    (evidenceAt_lln k) h.pivot

theorem LocalIndex.inference
    (h : LocalIndex (PositivePayoff.likelihood M) (.gaussian M) t D k)
    (ht : 0 < t) (hd : 0 < D) (hm : ∀ n, Measurable (k n))
    (hu : ∀ n, 0 ≤ u n) (hl : Tendsto u atTop (𝓝 t)) :
    EvidenceLimits M k u := by
  obtain ⟨hclt,hb,hvar⟩ := h.evidence ht.le hd hm
  let v := evidenceAsymptoticVariance M t
  change Tendsto _ _ (𝓝 v) at hvar
  let F := scalarEvidenceTests M
  have hv : 0 < v := (limitCov_evidence_pos M F ht.le).trans_eq
    (limitCov_evidence_diagonal M F ht.le)
  have htrend : Tendsto (fun n => evidenceAsymptoticVariance M (u n)) atTop (𝓝 v) := by
    have he := (continuousAt_evidenceVariance M F ht).tendsto.comp hl
    rw [limitCov_evidence_diagonal M F ht.le] at he
    exact he.congr fun n => limitCov_evidence_diagonal M F (hu n)
  have hf := EvidenceBounds.likelihood M
  let V := fun n ω => g3EvidenceVariance M n (k n ω) ω
  have hfit (ε : ℝ) (hε : 0 < ε) :
      Tendsto (fun n => runLaw M.toSamplerData n {ω | ε ≤ |V n ω - v|}) atTop (𝓝 0) := by
    unfold v
    rw [← limitCov_evidence_diagonal M F ht.le,← markedLimitCov_likelihood]
    exact g3TotalCov_at_index M ht.le hf hf k
      (fun _ => h.clock (RefreshSchedule.gaussian_reversible M) ht.le hd) ε hε
  refine ⟨hb,by simpa only [sub_self] using hvar.sub htrend,
    by simpa only [div_self hv.ne'] using! hvar.div htrend hv.ne',?_,?_,?_⟩
  · intro ε hε
    simpa only [div_div] using varianceRatio_of_common_limit (runLaw M.toSamplerData)
      V _ hv hvar hfit ε hε
  · refine studentized_gaussian_rows hv hclt (fun _ => measurable_const) ?_
    intro ε hε
    apply tendsto_const_nhds.congr'
    filter_upwards [Metric.tendsto_nhds.mp htrend ε hε] with n hn
    rw [Real.dist_eq] at hn
    simp [hn.not_ge]
  · have hmV (n) : Measurable (V n) :=
      measurable_g3TotalCov_at_index (.gaussian M) hf.meas hf.meas n (hm n)
    simpa only [g3EvidenceSE,evidenceError,V,div_div_eq_mul_div,mul_comm (Real.sqrt _)] using
      studentized_gaussian_rows hv hclt hmV hfit

end ParticleReview.Shrinking
