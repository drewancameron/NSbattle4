module

public import ParticleMenuStop
public import ParticleMenuAugment
import ParticleRandomRankEvidence

/-! # Stopped reports for the original prior

The selector and the first strict hit use the augmented state. Marks depend
only on the original state, so their centers integrate against the original
prior. The same variance works for all selectors tracking the given clock. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology

namespace ParticleReview.Menu.Lift.Stopped

variable {d : ℕ} {M : Model d} {E : Type*} [MeasurableSpace E]
    {ι : Type} [MeasurableSpace ι] {π : Measure E} [IsProbabilityMeasure π]
    {z : E × ℝ → ℝ} {K : ι → Fin M.T → Kernel (E × ℝ) (E × ℝ)}
    {D : Lift M (π.prod unitDraw) z K} {i : ℝ → ι} {δ t : ℝ} {L u : E → ℝ}
    {Q : Selector (E × ℝ) ι → Prop} (h : D.Stopped (fun p : E × ℝ => L p.1) i δ t Q)

include h

/-- Completed totals of bounded signed marks at the first strict hit. -/
theorem total_original (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetTotal C n ζ
        (D.targetIndex C (fun p => L p.1) δ n ζ) (fun p => u p.1)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - ∫ x, u x ∂π))
        atTop id (targetLaw M (π.prod unitDraw)) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M (π.prod unitDraw) n) - ∫ x, u x ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M (π.prod unitDraw) n))
        atTop (𝓝 V) := by
  obtain ⟨U,hU⟩ := bu
  rw [← RandomRank.payoff_integral π hu]
  exact h.total (hu.comp measurable_fst) ⟨U,fun p => hU p.1⟩

/-- Evidence for the original score, with actual scaled bias and variance. -/
theorem evidence_original (hL : Measurable L) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetTotal C n ζ
        (D.targetIndex C (fun p => L p.1) δ n ζ) (fun p => L p.1)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - ∫ x, L x ∂π))
        atTop id (targetLaw M (π.prod unitDraw)) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M (π.prod unitDraw) n) - ∫ x, L x ∂π)) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M (π.prod unitDraw) n))
        atTop (𝓝 V) :=
  h.total_original hL hb

/-- Posterior expectation centered at the original ratio of integrals. -/
theorem posterior_original (hL : Measurable L) (hu : Measurable u)
    (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) :
    ∃ V : ℝ, 0 ≤ V ∧ ∀ C, Q C →
      let Y := fun n ζ => D.targetPosterior C (fun p => L p.1) (fun p => u p.1) n ζ
        (D.targetIndex C (fun p => L p.1) δ n ζ)
      (∀ n, Measurable (Y n)) ∧
      TendstoInDistribution (fun n ζ => Real.sqrt (population n) *
        (Y n ζ - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π)))
        atTop id (targetLaw M (π.prod unitDraw)) (gaussianReal 0 V.toNNReal) ∧
      Tendsto (fun n => Real.sqrt (population n) *
        ((∫ ζ, Y n ζ ∂targetLaw M (π.prod unitDraw) n) - (∫ y, L y * u y ∂π) / (∫ y, L y ∂π))) atTop (𝓝 0) ∧
      Tendsto (fun n => population n * variance (Y n) (targetLaw M (π.prod unitDraw) n)) atTop (𝓝 V) := by
  obtain ⟨U,hU⟩ := bu
  rw [← RandomRank.payoff_integral π (g := fun x => L x * u x) (hL.mul hu),
    ← RandomRank.payoff_integral π hL]
  exact h.posterior (hu.comp measurable_fst) ⟨U,fun p => hU p.1⟩

end ParticleReview.Menu.Lift.Stopped
