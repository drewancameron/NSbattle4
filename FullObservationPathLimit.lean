module

public import FullObservationMoments
public import ExtendedEvidencePathLimit
public import LiveCompanion
import PolygonProjectionTransfer

/-! # The joint fixed-horizon theorem from a continuous approximation on each physical row -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

/-- A single full-vector Gaussian law supplies both path limits, their moments,
the joint evidence components and the strictly stopped estimator. -/
theorem jointCLT_of_fullObservation_approximation (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (ν : ProbabilityMeasure (LimitPaths H (Coord m l))) (hg : GaussianPathLaw M F H ν)
    (X : (n : ℕ) → Noise M.toSamplerData n → LimitPaths H (Coord m l))
    (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) ν.toMeasure)
    (hmX : ∀ n, Measurable (X n)) (E : (n : ℕ) → Noise M.toSamplerData n → ℝ)
    (hmE : ∀ n, Measurable (E n)) (hiE : ∀ n, MemLp (E n) 2 (runLaw M.toSamplerData n))
    (htE : Tendsto (fun n => lpNorm (E n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0))
    (hclose : ∀ n ω (t : ClockInterval H), ‖fluctuation M F n ω t - X n ω t‖ ≤ E n ω) :
    JointCLTConclusion M F H := by
  have hp := tendstoInDistribution_polygon_of_uniform_L2 hX hmX (Y := fluctuation M F)
    (fun n t ht i => (measurable_pi_apply i).comp
      ((finiteJumpExpansion_fluctuation M F hH id n).measurable_value ⟨t,ht⟩))
    hmE hiE htE hclose
  obtain ⟨hrm,hpm⟩ := fullObservation_pathMoments M F hH ν hg X hX hmX E hmE hiE htE hclose hp
  apply (ProofPlan.generalJointCLT_iff_paths M F H hH).2
  refine ⟨ν,hg,?_,?_,hrm,hpm,withEvidence_j1Weak_of_uniform_approximation M F hH ν X hX E hiE htE hclose⟩
  · refine ⟨samplerRawPath M F hH,continuousDPath,fun _ => ae_of_all _ (fun _ _ => rfl),
      ae_of_all _ (fun w t => ?_),inferInstance,inferInstance,?_⟩
    · simp [continuousDPath,pathValue,t.2]
    · exact tendstoInDistribution_DPath_of_uniform_L2 hX (measurable_samplerRawPath M F hH) hiE htE hclose
  · refine ⟨fun n ω => polygonPath (by omega : 0 < n+2) H (fluctuation M F n ω),id,
      fun _ => ae_of_all _ (fun _ _ => rfl),ae_of_all _ (fun w t => ?_),
      inferInstance,inferInstance,hp⟩
    simp [pathValue,t.2]

end NestedSampling
