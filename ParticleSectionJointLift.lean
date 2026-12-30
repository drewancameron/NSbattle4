module

public import ParticleSectionResponse
public import BackwardNoiseVector
import InitialObservationCLT

/-! # Joint Gaussian limits on the direct labelled row

Each coordinate may have a different negligible error. A finite union
controls the error of the vector on the same direct stream, including
when the limiting covariance is singular. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology Set
namespace ParticleReview.Growing
open Pool

variable {X Ω : Type} [MeasurableSpace X] [MeasurableSpace Ω]

def SectionJointGaussian (π : Measure X) (μ : Measure Ω)
    [IsProbabilityMeasure π] [IsProbabilityMeasure μ] {p : ℕ}
    (Y : ∀ n, DirectNoise X Ω n → Fin p → ℝ) (M : Matrix (Fin p) (Fin p) ℝ) :=
  TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
    (fun n ζ => WithLp.toLp 2 (Y n ζ)) atTop id (directLaw π μ) (multivariateGaussian 0 M)

/-- Coordinatewise convergence in probability on the original row
preserves a joint Gaussian limit. -/
theorem SectionJointGaussian.perturb {p : ℕ}
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {Y Z : ∀ n, DirectNoise X Ω n → Fin p → ℝ} {M : Matrix (Fin p) (Fin p) ℝ}
    (hy : SectionJointGaussian π μ Y M)
    (hm : ∀ n i, Measurable (fun ζ => Y n ζ i))
    (hm' : ∀ n i, Measurable (fun ζ => Z n ζ i))
    (he : ∀ i (ε : ℝ), 0 < ε → Tendsto (fun n =>
      directLaw π μ n {ζ | ε ≤ |Z n ζ i - Y n ζ i|}) atTop (𝓝 0)) :
    SectionJointGaussian π μ Z M := by
  unfold SectionJointGaussian at hy ⊢
  refine tendstoInDistribution_of_row_perturbation (Ω := DirectNoise X Ω) hy
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hm' n)))
    (fun n => (WithLp.measurable_toLp 2 _).comp (Measurable.of_eval (hm n))) ?_
  intro ε hε
  obtain ⟨δ,hδ,hd⟩ := Metric.uniformContinuous_iff.mp
    (PiLp.uniformContinuous_toLp 2 (fun _ : Fin p => ℝ)) ε hε
  have hsum : Tendsto (fun n => ∑ i : Fin p, directLaw π μ n
      {ζ | δ ≤ |Z n ζ i - Y n ζ i|}) atTop (𝓝 0) := by
    simpa using tendsto_finsetSum (Finset.univ : Finset (Fin p)) fun i _ => he i δ hδ
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hsum
    (fun _ => zero_le) fun n => ?_
  refine (measure_mono fun ζ hζ => ?_).trans (measure_iUnion_fintype_le (directLaw π μ n) _)
  by_contra h
  simp only [mem_iUnion, mem_ofPred_eq, not_exists, not_le] at h
  have hdist : dist (Z n ζ) (Y n ζ) < δ :=
    (dist_pi_lt_iff hδ).mpr fun i => by simpa only [Real.dist_eq] using h i
  exact absurd hζ (not_le.mpr (by simpa only [dist_eq_norm] using hd hdist))

end ParticleReview.Growing
