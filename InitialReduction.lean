module

public import SingletonPathMoments
public import JointReduction
public import SurfaceJacobian
public import XiCovariance

/-! # Remaining inputs to the joint theorem at the singleton horizon -/

@[expose] public section
noncomputable section
open Set MeasureTheory ProbabilityTheory
namespace NestedSampling
variable {d m l : ℕ}

/-- At the singleton horizon both time integrals are empty and the driving
covariance is the initial prior covariance. Only shell normalization is needed. -/
theorem covarianceRegular_zero_of_surface_unit (M : Model d) (F : Tests M m l)
    (hunit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1) : covarianceRegular M F 0 := by
  have he {s : ℝ} (hs : s ∈ Icc 0 0) : s = 0 := le_antisymm hs.2 hs.1
  constructor
  · rintro a ha f hf ⟨C,hC⟩
    exact M.integrableOn_shell_of_tau_unit (hunit a ha) hf hC
  · exact hunit
  · intro t ht v hv f g _ _ _ _
    simp [he ht, he hv]
  · intro k t f a hf hb
    have hi (i : Fin k) : MemLp (f i) 2 M.prior := by
      obtain ⟨C,hC⟩ := hb i
      exact MemLp.of_bound (hf i).aestronglyMeasurable C (ae_of_all _ hC)
    simpa [xiCov, fun i => he (t i).2, backward_eq_of_le M (le_refl (0 : ℝ))] using
      testCov_sum_nonneg M.prior f a hi
  · intro t ht v hv f _ _
    simp [he hv]
  · intro t ht v hv c
    simp [he ht]
  · intro t ht c
    rw [he ht, ← initial_observation_cov_eq_limitCov, initialTestCov, covariance_self]
    · exact variance_nonneg ..
    · exact (initialObservationTest_memLp M F c).aestronglyMeasurable.aemeasurable

/-- The full statement of the challenge at H = 0 follows from physical shell
normalization and the raw path moments for its canonical initial Gaussian law. -/
theorem ProofPlan.assemble_zero (M : Model d) (F : Tests M m l)
    (hunit : ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1)
    (hMom : PathMoments M F 0 (fluctuation M F) (initialGaussianPathLaw M F)) :
    JointCLTConclusion M F 0 := by
  apply ProofPlan.assemble_of_fixedHorizon M F 0 le_rfl (backwardRegular_zero M)
    (covarianceRegular_zero_of_surface_unit M F hunit) (initialGaussianPathLaw M F)
    (initial_gaussianPathLaw M F) (initial_raw_j1Weak M F) (initial_polygon_uniformWeak M F)
    hMom _ (initial_withEvidence_j1Weak M F) (companionEstimates_zero M F)
  convert hMom using 2
  funext n ω t
  simp [polygon]

/-- The challenge includes unit shell normalization at every horizon. At zero it
is the only outstanding conclusion, since the canonical law supplies all path moments. -/
theorem ProofPlan.generalJointCLT_zero_iff_surface_unit (M : Model d) (F : Tests M m l) :
    JointCLTConclusion M F 0 ↔
      ∀ a ∈ Ioo (0 : ℝ) 1, tau M a (fun _ => 1) = 1 :=
  ⟨fun h => h.2.2.2.1.surface_unit,
    fun hunit => ProofPlan.assemble_zero M F hunit (initial_raw_pathMoments M F)⟩

end NestedSampling
