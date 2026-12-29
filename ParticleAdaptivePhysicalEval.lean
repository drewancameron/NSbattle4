module

public import ParticleAdaptivePhysicalPath
public import RecordCutSupMoments

/-! # Joint evaluations of the raw physical coordinates

Each entry has its own deterministic time in the closed interval. Evaluate
the continuous approximation first and use the uniform row error to return
to the original physical vector. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ}

theorem commonGaussianPhysicalEvaluations (M : Model d) {c C H : ℝ} (hc : 0 < c)
    (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) (F : Fin a → PhysicalTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      PhysicalEvaluations M c C κ F Q ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        S.PhysicalPathCLT c C κ F Q ∧ ∀ t : Fin a → ClockInterval H,
          TendstoInDistribution (fun n ω i => S.physicalValue F n ω (t i) i) atTop
            (fun w i => w (t i) i) (runLaw M.toSamplerData) Q.toMeasure := by
  let G := fun i => (F i).basis
  obtain ⟨Q,hL,both⟩ := commonGaussianRecordCutPathLaw M hc hcC κ hH G
  have h := physicalEvaluations_of_recordCut M κ hc hcC hH F Q hL
  refine ⟨_,h,?_⟩
  intro S hS
  have hQ := both S hS
  refine ⟨S.physicalPathCLT_of_recordCut κ hc hcC hS hH F Q h hQ,?_⟩
  intro t
  let g := physicalProjection (H := H) F
  let X := fun n ω => g (S.recordCutPolygonPath G H n ω)
  have hg : Continuous g := continuous_physicalProjection F
  have hx : TendstoInDistribution X atTop id (runLaw M.toSamplerData) (Q.map g).toMeasure := by
    have hX : TendstoInDistribution X atTop g (runLaw M.toSamplerData) Q.toMeasure :=
      hQ.polygon.continuous_comp hg
    refine ⟨hX.forall_aemeasurable,measurable_id.aemeasurable,?_⟩
    simpa only [Measure.map_id,ProbabilityMeasure.toMeasure_map] using hX.tendsto
  let ev := fun w : LimitPaths H (Fin a) => fun i => w (t i) i
  have he : Continuous ev := continuous_pi fun i =>
    (continuous_apply i).comp (continuous_eval_const (t i))
  obtain ⟨E,hmE,⟨hi,ht⟩,hd⟩ := S.physicalProjection_error κ hc hcC hS F hH
  apply perturbation_of_row_L2 (hx.continuous_comp he)
    (fun n => Measurable.of_eval fun i => S.measurable_physicalValue F n (t i) i)
    (fun n => he.measurable.comp (hg.measurable.comp (S.measurable_recordCutPolygonPath G H n)))
    hmE hi ht
  intro n ω
  have hE := (norm_nonneg _).trans (hd n ω ⟨0,le_rfl,hH⟩)
  apply (pi_norm_le_iff_of_nonneg hE).mpr
  intro i
  exact (norm_le_pi_norm (S.physicalValue F n ω (t i) - X n ω (t i)) i).trans (hd n ω (t i))

end ParticleReview
