module

public import ParticleShrinkingGaussian
import all ParticleModerateCutoff

/-! # Convergence in probability on the original rows

Use a filter on pairs of a row number and its noise. The complement
of an eventual event has outer probability tending to zero. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The filter of events with vanishing failure probability on the original sampler. -/
def probabilityRows : Filter (Σ n, Noise M.toSamplerData n) :=
  Filter.comk (fun s => Tendsto (fun n => (runLaw M.toSamplerData n).real
      (Sigma.mk n ⁻¹' s)) atTop (𝓝 0))
    (by simp)
    (by
      intro t ht s hs
      exact squeeze_zero (fun _ => measureReal_nonneg)
        (fun _ => measureReal_mono (preimage_mono hs)) ht)
    (by
      intro s hs t ht
      have h := hs.add ht
      rw [zero_add] at h
      exact squeeze_zero (fun _ => measureReal_nonneg) (fun _ => measureReal_union_le _ _) h)

theorem probabilityRows_atTop : Tendsto Sigma.fst (probabilityRows M) atTop := by
  apply tendsto_atTop.2
  intro k
  change Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | ¬ k ≤ n}) atTop (𝓝 0)
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [eventually_ge_atTop k] with n hn
  simp [hn]

theorem probabilityRows_real_iff {X : (Σ n, Noise M.toSamplerData n) → ℝ} {c : ℝ} :
    Tendsto X (probabilityRows M) (𝓝 c) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ε ≤ |X ⟨n,ω⟩ - c|}) atTop (𝓝 0) := by
  rw [Metric.tendsto_nhds]
  refine forall_congr' fun ε => forall_congr' fun _ => ?_
  change Tendsto (fun n => (runLaw M.toSamplerData n).real
    {ω | ¬ dist (X ⟨n,ω⟩) c < ε}) atTop (𝓝 0) ↔ _
  simp only [not_lt,Real.dist_eq]

theorem probabilityRows_iff {X : (Σ n, Noise M.toSamplerData n) → ℝ} {c : ℝ} :
    Tendsto X (probabilityRows M) (𝓝 c) ↔
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |X ⟨n,ω⟩ - c|}) atTop (𝓝 0) := by
  rw [probabilityRows_real_iff]
  refine forall_congr' fun ε => forall_congr' fun _ => ⟨fun h => ?_,fun h => ?_⟩
  · have hh := ENNReal.tendsto_ofReal h
    rw [ENNReal.ofReal_zero] at hh
    exact hh.congr fun _ => ofReal_measureReal
  · simpa only [ENNReal.toReal_zero,Function.comp_def,measureReal_def] using
      (ENNReal.tendsto_toReal ENNReal.zero_ne_top).comp h

/-- The assigned mass divided by the tolerance estimates the evidence. -/
theorem probabilityRows_weight {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun z => remainingWeight z.1 (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) / δ z.1)
      (probabilityRows M) (𝓝 M.evidence) := by
  rw [probabilityRows_real_iff]
  exact fun _ h => assigned_mass M hδ hd h

end ParticleReview.Shrinking
