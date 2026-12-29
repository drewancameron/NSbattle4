module

public import ParticleLateLaw

/-! # Studentized evidence at every shrinking positive tolerance

The same strict uncapped stopping event supplies the observed full
evidence and every family score. The variance ratio uses the actual
variance of this output, including the random stopping decision.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} {n : ℕ} {f : Point d → ℝ} {A B C η : ℝ}
open ProbabilityTheory
variable (M) {δ : ℕ → ℝ}

theorem shrinking_studentization_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let Z := fun n => stoppedTotal M (hδ n) n
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
    let se := fun n ω => g3EvidenceSE M n (K n ω) ω
    let w := fun n => variance (Z n) (runLaw M.toSamplerData n)
    0 < lateVariance M ∧
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Z n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    Tendsto (fun n => population n * w n) atTop (𝓝 (lateVariance M)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(V n ω / population n) / w n - 1|}) atTop (𝓝 0)) ∧
    Tendsto (fun n => runLaw M.toSamplerData n {ω | V n ω ≤ 0}) atTop (𝓝 0) ∧
    TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / Real.sqrt (w n))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => (Z n ω - M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) ∧
    TendstoInDistribution (fun n ω => Z n ω * (Real.log (Z n ω) - Real.log M.evidence) / se n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro Z K V se w
  obtain ⟨hl,t,hpos,_,h⟩ := shrinkingEvidence_all M hδ hd
  have he : Z = evidenceAt M K := by
    funext n ω
    exact Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
      (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
  unfold w
  rw [he]
  exact ⟨lateVariance_pos M,hl.clt,hl.variance,h.ratio,h.fit_positive,
    h.trueCLT (fun n => (hpos n).1.le),h.pivot,h.logPivot (fun n => measurable_stopIndex ..)⟩

end ParticleReview.Shrinking
