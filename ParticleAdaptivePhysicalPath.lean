module

public import ParticleAdaptivePhysicalProjection
public import ParticleAdaptivePhysicalBounds
public import PolygonProjectionTransfer
import all ParticleAdaptiveCutMoments

/-! # Joint physical path law and all mixed moments

The same projected continuous law describes the two algorithms separately.
It covers the actual vector in J₁ and the polygon of that vector through H
in the uniform topology. The approximation takes place on each original row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C : ℝ}

namespace AdaptiveRule

structure PhysicalPathCLT (S : AdaptiveRule M) (c C κ : ℝ)
    (F : Fin a → PhysicalTest d) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure (S.physicalValue F) pathValue
  uniform : UniformWeak H (runLaw M.toSamplerData) Q.toMeasure (S.physicalPolygon F H) pathValue
  rawMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (S.physicalValue F) Q
    (fun s i t j => physicalCov M c C κ s (F i) t (F j))
  polygonMoments : ProjectedPathMoments H (runLaw M.toSamplerData) (S.physicalPolygon F H) Q
    (fun s i t j => physicalCov M c C κ s (F i) t (F j))

/-- Project the limiting source law only after establishing the uniform
comparison. For the raw vector use the identity time change in every entry. -/
theorem physicalPathCLT_of_recordCut (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c)
    (hcC : c ≤ C) (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    (hH : 0 ≤ H) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : PhysicalEvaluations M c C κ F (Q.map (physicalProjection F)))
    (hQ : S.RecordCutConvergence (fun i => (F i).basis) Q) :
    S.PhysicalPathCLT c C κ F (Q.map (physicalProjection F)) := by
  let μ := runLaw M.toSamplerData
  let G := fun i => (F i).basis
  let g := physicalProjection (H := H) F
  let ν := Q.map g
  let X := fun n ω => g (S.recordCutPolygonPath G H n ω)
  let K := fun s i t j => physicalCov M c C κ s (F i) t (F j)
  have hg : Continuous g := continuous_physicalProjection F
  have hX : TendstoInDistribution X atTop g μ Q.toMeasure := hQ.polygon.continuous_comp hg
  have hx : TendstoInDistribution X atTop id μ ν.toMeasure := by
    refine ⟨hX.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [ν,Measure.map_id,ProbabilityMeasure.toMeasure_map] using hX.tendsto
  have hm n : Measurable (X n) := hg.measurable.comp (S.measurable_recordCutPolygonPath G H n)
  obtain ⟨E,hmE,⟨hi,ht⟩,hd⟩ := S.physicalProjection_error κ hc hcC hS F hH
  have hp : TendstoInDistribution (S.physicalPolygonPath F H) atTop id μ ν.toMeasure :=
    tendstoInDistribution_polygon_of_uniform_L2 hx hm
      (fun n t _ => S.measurable_physicalValue F n t) hmE hi ht hd
  have hr := S.physical_pathSup_integral_pow κ hc hcC hS F hH
  have hmp := S.measurable_physicalPolygonPath F H
  refine ⟨?_,?_,?_,?_⟩
  · refine ⟨S.physicalRawPath F hH,continuousDPath,fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ (fun w t => by simp [continuousDPath,pathValue,t.2]),inferInstance,inferInstance,?_⟩
    exact tendstoInDistribution_DPath_of_uniform_L2 hx (S.measurable_physicalRawPath F hH) hi ht hd
  · exact ⟨S.physicalPolygonPath F H,id,fun _ => ae_of_all _ fun _ _ => rfl,
      ae_of_all _ (fun w t => by simp [pathValue,t.2]),inferInstance,inferInstance,hp⟩
  · exact projectedMoments_of_approximation hH μ ν K hL.mean hL.covariance (S.physicalValue F)
      (fun n => (S.finiteJumpExpansion_physical F hH n).measurable_value)
      (fun n => (S.finiteJumpExpansion_physical F hH n).bounded)
      (S.measurable_physical_pathSup F hH)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).1⟩) X hx hm E hmE hi ht hd
  · exact projectedMoments_of_approximation hH μ ν K hL.mean hL.covariance (S.physicalPolygon F H)
      (fun n t => ContinuousMap.measurable_iff_eval.mp (hmp n) t)
      (fun n ω => ⟨_,forall_mem_range.mpr (S.physicalPolygonPath F H n ω).norm_coe_le_norm⟩)
      (S.measurable_physical_polygon_pathSup F H)
      (fun j => ⟨_,fun n => ((hr j).choose_spec n).2⟩)
      _ hp hmp (fun _ _ => 0) (fun _ => measurable_const) (fun _ => memLp_const (0:ℝ))
      (by simp) (fun n ω t => by
        change ‖S.physicalPolygonPath F H n ω t - S.physicalPolygonPath F H n ω t‖ ≤ 0
        simp)

end AdaptiveRule

/-- Joint G5.44 and G5.51 with records and moving cuts. The shared law
precedes the choice of algorithm. No unit entry is required in the list. -/
theorem commonGaussianPhysicalPathLaw_with_moments (M : Model d) (hc : 0 < c)
    (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      PhysicalEvaluations M c C κ F Q ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        S.PhysicalPathCLT c C κ F Q := by
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw M hc hcC κ hH (fun i => (F i).basis)
  have h := physicalEvaluations_of_recordCut M κ hc hcC hH F Q hL
  exact ⟨_,h,fun S hS => S.physicalPathCLT_of_recordCut κ hc hcC hS hH F Q h (both S hS)⟩

end ParticleReview
