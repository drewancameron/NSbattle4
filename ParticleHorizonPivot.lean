module

public import ParticleHorizonLaw

/-! # Studentization at the uncapped shrinking likelihood stop

The original run supplies the evidence and all the recorded G3 scores.
The true-variance normalization is included for comparison. The floor
on the tolerance is deterministic and its rate is unspecified.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {k : EventRule M} {u : ℕ → ℝ}

theorem EvidenceLimits.trueCLT (h : EvidenceLimits M k u) (hu : ∀ n, 0 ≤ u n) :
    TendstoInDistribution (fun n ω => (evidenceAt M k n ω - M.evidence) /
      Real.sqrt (ProbabilityTheory.variance (evidenceAt M k n) (runLaw M.toSamplerData n)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  let v n := evidenceAsymptoticVariance M (u n)
  let w n := ProbabilityTheory.variance (evidenceAt M k n) (runLaw M.toSamplerData n)
  have hv (n) : 0 < v n := (limitCov_evidence_pos M (scalarEvidenceTests M) (hu n)).trans_eq
    (limitCov_evidence_diagonal M _ (hu n))
  let R := fun n => population n * w n / v n
  have hl : Tendsto R atTop (𝓝 1) := h.scale
  have hclt := h.clt
  rw [← Real.toNNReal_one] at hclt
  have hnorm := studentized_gaussian_rows (V := fun n _ => R n) one_pos hclt
    (fun _ => measurable_const) (by
      intro ε hε
      apply tendsto_const_nhds.congr'
      filter_upwards [Metric.tendsto_nhds.mp hl ε hε] with n hn
      rw [Real.dist_eq] at hn
      simp [hn.not_ge])
  refine hnorm.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun _ => rfl)
  have hn : 0 < population n := by unfold population; positivity
  change Real.sqrt (population n) * (evidenceAt M k n ω - M.evidence) / Real.sqrt (v n) /
      Real.sqrt (population n * w n / v n) = _ / Real.sqrt (w n)
  rw [Real.sqrt_div' _ (hv n).le,Real.sqrt_mul hn.le,
    div_div_div_cancel_right₀ (Real.sqrt_pos.mpr (hv n)).ne',
    mul_div_mul_left _ _ (Real.sqrt_pos.mpr hn).ne']

theorem EvidenceLimits.fit_positive (h : EvidenceLimits M k u) :
    Tendsto (fun n => runLaw M.toSamplerData n {ω | g3EvidenceVariance M n (k n ω) ω ≤ 0})
      atTop (𝓝 0) := by
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds (h.ratio 1 one_pos)
    (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  have he : g3EvidenceVariance M n (k n ω) ω = 0 :=
    le_antisymm hω (g3EvidenceVariance_nonneg ..)
  simp [he]

variable (M)

/-- The standard error and the log standard error both use the fit
through the stopping replacement. The ratio concerns the variance
under the actual row law, including the first-hit randomness. -/
theorem shrinking_studentization :
    ∃ a : ℕ → ℝ, (∀ n, 0 < a n) ∧ Antitone a ∧ Tendsto a atTop (𝓝 0) ∧
      ∀ (δ : ℕ → ℝ) (hδ : ∀ n, 0 < δ n), Tendsto δ atTop (𝓝 0) →
        (∀ᶠ n in atTop, a n ≤ δ n) →
        let Z := fun n => stoppedTotal M (hδ n) n
        let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
        let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
        let se := fun n ω => g3EvidenceSE M n (K n ω) ω
        let w := fun n => variance (Z n) (runLaw M.toSamplerData n)
        (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
          ε ≤ |(V n ω / population n) / w n - 1|}) atTop (𝓝 0)) ∧
        Tendsto (fun n => runLaw M.toSamplerData n {ω | V n ω ≤ 0}) atTop (𝓝 0) ∧
        TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / Real.sqrt (w n))
          atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
        TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / se n ω)
          atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
        TendstoInDistribution (fun n ω => Z n ω * (Real.log (Z n ω) - Real.log M.evidence) / se n ω)
          atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨a,ha,hm,ht,hw⟩ := shrinkingEvidence M
  refine ⟨a,ha,hm,ht,?_⟩
  intro δ hδ hd hfloor Z K V se w
  obtain ⟨t,hpos,_,h⟩ := hw δ hδ hd hfloor
  have he : Z = evidenceAt M K := by
    funext n ω
    exact Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
      (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
  unfold w
  rw [he]
  exact ⟨h.ratio,h.fit_positive,h.trueCLT (fun n => (hpos n).1.le),h.pivot,
    h.logPivot (fun n => measurable_stopIndex _ n _)⟩

end ParticleReview.Shrinking
