module

public import ShellConsequences
public import ProjectionVariance
public import SurfaceFiniteness

/-! # Deterministic regularity and the remaining fixed-horizon particle conclusions -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d m l : ℕ}

/-- All physical surface, driving covariance and evidence projection regularity fields
follow from the original model assumptions. -/
theorem covarianceRegular_of_model (M : Model d) (F : Tests M m l) (H : ℝ) :
    covarianceRegular M F H := by
  obtain ⟨z, hz⟩ := M.minimum_zero
  have hτ := fun (a : Ioo (0 : ℝ) 1) (g : Point d → ℝ) (_ : Measurable g)
    (_ : ∃ B : ℝ, ∀ x, |g x| ≤ B) => M.tau_eq_massAngularTrace hz a g
  constructor
  · rintro a ha f hf ⟨B,hB⟩
    exact M.integrableOn_massShell ⟨a,ha⟩ hf hB
  · exact surface_unit_of_model M
  · intro t ht v hv f g hf hg bf bg
    exact backwardBirthCov_integrableOn M hz hτ ht.1 hv.1 hf hg bf bg
  · exact xiCov_positive_semidefinite M hz hτ
  · intro t _ v _ f hf bf
    exact EvidenceBounds.inner_evidence M hz hτ t v hf bf
  · intro t _ v _ c
    exact EvidenceBounds.outer_evidence M hz hτ F t v c
  · intro t ht c
    exact limitCov_self_nonneg M F ht.1 c

/-- A common Gaussian law with raw and polygon convergence, moments for both paths
and joint convergence of the evidence components, together with the companion estimates,
is equivalent to the full challenge, including observation moments and uncapped stopping. -/
theorem ProofPlan.generalJointCLT_iff_paths_and_companions (M : Model d) (F : Tests M m l)
    (H : ℝ) (hH : 0 ≤ H) :
    JointCLTConclusion M F H ↔
      (∃ ν : ProbabilityMeasure (LimitPaths H (Coord m l)),
        GaussianPathLaw M F H ν ∧
        J1Weak H (runLaw M.toSamplerData) ν.toMeasure (fluctuation M F) pathValue ∧
        UniformWeak H (runLaw M.toSamplerData) ν.toMeasure
          (fun n ω => polygon H (n+2) (fluctuation M F n ω)) pathValue ∧
        PathMoments M F H (fluctuation M F) ν ∧
        PathMoments M F H (fun n ω => polygon H (n+2) (fluctuation M F n ω)) ν ∧
        J1Weak H (runLaw M.toSamplerData) ν.toMeasure (withEvidence M F) (withEvidenceLimit M F)) ∧
      CompanionEstimates M F H := by
  constructor
  · rintro ⟨_, _, _, _, paths, _, companions, _⟩
    exact ⟨paths, companions⟩
  · rintro ⟨⟨ν, gauss, raw, poly, rawMom, polyMom, parts⟩, companions⟩
    exact ProofPlan.assemble_of_fixedHorizon M F H hH (backwardRegular_of_model M H)
      (covarianceRegular_of_model M F H) ν gauss raw poly rawMom polyMom parts companions

end NestedSampling
