module

public import ParticleMeshMomentJoint
public import ParticleMeshWeak
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # The limiting rank moment and independence of the corrected evidence

One probability law works simultaneously for every shrinking tolerance
used for the evidence. The deterministic mesh uses only u and the row.
The finite integral description is given in ParticleMeshIdentification. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {u p : ℝ} {δ : ℕ → ℝ}

def meshMomentLaw (u p : ℝ) (n : ℕ) : ProbabilityMeasure ℝ :=
  ⟨(runLaw M.toSamplerData n).map (fun ω => meshMoment M p n ω (meshIndex u n)),
    (Measure.isProbabilityMeasure_map_iff
      (meshMoment_measurable M p n (meshIndex u n)).aemeasurable).mpr inferInstance⟩

theorem meshRankLaw_exists (hu : 0 < u) (hp : 0 < p) :
    ∃ μ : ProbabilityMeasure ℝ, Tendsto (meshMomentLaw M u p) atTop (𝓝 μ) := by
  refine mesh_weak_of_char M.toSamplerData (fun n ω => meshMoment M p n ω (meshIndex u n))
    (fun n => meshMoment_measurable ..) (meshMoment_tight M u hp.le) ?_
  intro r
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  obtain ⟨c,hc,_⟩ := meshMoment_joint_limit M hu hp
    (δ := fun n => (population n)⁻¹) (fun n => by unfold population; positivity)
    hN.inv_tendsto_atTop r 0
  exact ⟨c,hc⟩

/-- Law of the pth live rank moment in units of 1/N at remaining weight u/N. -/
def meshRankLaw (hu : 0 < u) (hp : 0 < p) : ProbabilityMeasure ℝ :=
  (meshRankLaw_exists M hu hp).choose

theorem meshMoment_weak (hu : 0 < u) (hp : 0 < p) :
    Tendsto (meshMomentLaw M u p) atTop (𝓝 (meshRankLaw M hu hp)) :=
  (meshRankLaw_exists M hu hp).choose_spec

theorem meshMoment_char (hu : 0 < u) (hp : 0 < p) (r : ℝ) :
    Tendsto (fun n => ∫ ω, meshPhase r (meshMoment M p n ω (meshIndex u n))
      ∂runLaw M.toSamplerData n) atTop (𝓝 (charFun (meshRankLaw M hu hp : Measure ℝ) r)) := by
  refine (ProbabilityMeasure.tendsto_iff_tendsto_charFun.mp (meshMoment_weak M hu hp) r).congr ?_
  exact fun n => charFun_row (meshMoment_measurable M p n (meshIndex u n)).aemeasurable r

theorem meshMoment_joint (hu : 0 < u) (hp : 0 < p)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (r s : ℝ) :
    Tendsto (fun n => ∫ ω, meshPhase r (meshMoment M p n ω (meshIndex u n)) *
        meshEvidencePhase M δ s n ω ∂runLaw M.toSamplerData n) atTop
      (𝓝 (charFun (meshRankLaw M hu hp : Measure ℝ) r *
        (Real.exp (-(s^2/2) * lateVariance M) : ℂ))) := by
  obtain ⟨c,hc,h⟩ := meshMoment_joint_limit M hu hp hδ hd r s
  rw [← tendsto_nhds_unique hc (meshMoment_char M hu hp r)]
  exact h

end ParticleReview.Shrinking
