module

public import ParticleAdaptiveCutPolygon

/-! # Common Gaussian path law for fixed records and moving strict cuts

The two samplers evolve their own clouds. All deterministic evaluations
of either limit have the same jointly Gaussian distribution. This determines
the law on continuous vector paths, including when the covariance is singular.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C κ : ℝ}

/-- The mixed evaluation laws uniquely determine the continuous path law. -/
theorem RecordCutEvaluations.unique {F : Fin a → RecordCutTest d}
    {Q R : ProbabilityMeasure (LimitPaths H (Fin a))}
    (hQ : RecordCutEvaluations M c C κ F Q) (hR : RecordCutEvaluations M c C κ F R)
    (hH : 0 ≤ H) : Q = R :=
  fixedPathLaw_ext hH fun p t i => Subtype.ext ((hQ p t i).trans (hR p t i).symm)

/-- Both path topologies on one physical row. Keep the concrete polygon
map available for taking its moments. -/
structure AdaptiveRule.RecordCutConvergence (S : AdaptiveRule M)
    (F : Fin a → RecordCutTest d) (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  raw : J1Weak H (runLaw M.toSamplerData) Q.toMeasure (S.recordCutValue F) pathValue
  polygon : TendstoInDistribution (S.recordCutPolygonPath F H) atTop id
    (runLaw M.toSamplerData) Q.toMeasure

theorem AdaptiveRule.RecordCutConvergence.uniform {S : AdaptiveRule M}
    {F : Fin a → RecordCutTest d} {Q : ProbabilityMeasure (LimitPaths H (Fin a))}
    (h : S.RecordCutConvergence F Q) :
    UniformWeak H (runLaw M.toSamplerData) Q.toMeasure (S.recordCutPolygon F H) pathValue := by
  exact ⟨S.recordCutPolygonPath F H,id,fun _ => ae_of_all _ fun _ _ => rfl,
    ae_of_all _ (fun w t => by simp [pathValue,t.2]),inferInstance,inferInstance,h.polygon⟩

/-- G5.32 on the clipped survivor row and the oracle row. For any ordered
list of bounded Borel records and moving cuts, one continuous law works
for the two raw vectors in J₁ and both polygons in the uniform topology. -/
theorem commonGaussianRecordCutPathLaw (M : Model d) (hc : 0 < c) (hcC : c ≤ C)
    (κ : ℝ) (hH : 0 ≤ H) (F : Fin a → RecordCutTest d) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      RecordCutEvaluations M c C κ F Q ∧
      ∀ S : AdaptiveRule M, S = clippedRule M c C κ ∨ S = oracleRule M c C κ →
        S.RecordCutConvergence F Q := by
  obtain ⟨Q,hQ,eQ⟩ := (clippedRule M c C κ).recordCutPolygonPath_clt κ hc hcC (.inl rfl) F hH
  obtain ⟨R,hR,eR⟩ := (oracleRule M c C κ).recordCutPolygonPath_clt κ hc hcC (.inr rfl) F hH
  have he := eR.unique eQ hH
  refine ⟨Q,eQ,fun S hS => ?_⟩
  have hp : TendstoInDistribution (S.recordCutPolygonPath F H) atTop id
      (runLaw M.toSamplerData) Q.toMeasure := by
    rcases hS with rfl | rfl
    · exact hQ
    · exact he ▸ hR
  exact ⟨S.recordCut_raw_j1Weak_of_polygon κ hc hcC hS F hH Q hp,hp⟩

end ParticleReview
