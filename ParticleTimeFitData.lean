module

public import ParticleTimePilotLimit
public import ParticleMeshEndpoint
public import ParticleLateStopRemainder
import StoppingMeasurability

/-! # Observable inputs to the bias and variance fit at the population mesh

The pilot uses the earlier live minimum. The rescaled assigned mass and
the contribution from the evidence use the target hit on that same row.
No deterministic crossing is needed to compute the three inputs. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- The argument of the rank law is strictly positive on every stream. -/
def timeFitMass (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : Set.Ioi (0:ℝ) :=
  ⟨population n * remainingWeight n (stopIndex M.toSamplerData n ω (δ n)),
    mul_pos (by unfold population; positivity) (Real.exp_pos _)⟩

/-- The G3 contribution to the scaled time variance in the critical dimension. -/
def timeFitEvidence (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  g3EvidenceVariance M n (stopIndex M.toSamplerData n ω (δ n)) ω /
    (normalizedRemainder M δ n ω)^2

theorem measurable_timeFitMass (δ : ℕ → ℝ) (n : ℕ) : Measurable (timeFitMass M δ n) :=
  (((measurable_of_countable (remainingWeight n)).comp
    (measurable_stopIndex M.toSamplerData n (δ n))).const_mul (population n)).subtype_mk

theorem measurable_timeFitEvidence (δ : ℕ → ℝ) (n : ℕ) : Measurable (timeFitEvidence M δ n) := by
  have hv : Measurable (fun ω => g3EvidenceVariance M n
      (stopIndex M.toSamplerData n ω (δ n)) ω) :=
    measurable_g3TotalCov_at_index (.gaussian M) (EvidenceBounds.likelihood M).meas
      (EvidenceBounds.likelihood M).meas n (measurable_stopIndex M.toSamplerData n (δ n))
  exact hv.div ((measurable_normalizedRemainder M δ n).pow_const 2)

theorem timeFitMass_limit (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto (fun z => timeFitMass M δ z.1 z.2) (probabilityRows M)
      (𝓝 ⟨ρ * M.evidence, meshMass_pos M hr⟩) :=
  tendsto_subtype_rng.mpr (timePilot_mesh_mass M hδ hρ)

/-- The evidence contribution is consistent at every shrinking tolerance. -/
theorem timeFitEvidence_shrinking (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun z => timeFitEvidence M δ z.1 z.2) (probabilityRows M)
      (𝓝 (lateVariance M / M.evidence^2)) := by
  have hV : Tendsto (fun z => g3EvidenceVariance M z.1
      (stopIndex M.toSamplerData z.1 z.2 (δ z.1)) z.2) (probabilityRows M) (𝓝 (lateVariance M)) := by
    rw [probabilityRows_iff]
    exact g3EvidenceVariance_late M (gaussian_late_stop M hδ hd)
  have hX : Tendsto (fun z => normalizedRemainder M δ z.1 z.2)
      (probabilityRows M) (𝓝 M.evidence) := by
    rw [probabilityRows_iff]
    exact (normalizedRemainder_approx M hδ hd).evidence_lln
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  exact hV.div (hX.pow 2) (pow_ne_zero _ hz.ne')

theorem timeFitEvidence_limit (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto (fun z => timeFitEvidence M δ z.1 z.2) (probabilityRows M)
      (𝓝 (lateVariance M / M.evidence^2)) :=
  timeFitEvidence_shrinking M hδ (mesh_tolerance_zero hρ)

/-- Joint consistency of the three inputs on the original Gaussian row. -/
theorem timeFitData_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto (fun z => (timePilot M δ z.1 z.2, timeFitMass M δ z.1 z.2,
      timeFitEvidence M δ z.1 z.2)) (probabilityRows M)
      (𝓝 (meshPeakCoefficient M x, ⟨ρ * M.evidence, meshMass_pos M hr⟩,
        lateVariance M / M.evidence^2)) :=
  (timePilot_limit M hx hδ (mesh_tolerance_zero hρ)).prodMk_nhds
    ((timeFitMass_limit M hδ hr hρ).prodMk_nhds (timeFitEvidence_limit M hδ hρ))

end ParticleReview.Shrinking
