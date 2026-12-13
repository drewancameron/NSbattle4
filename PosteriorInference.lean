module

public import PosteriorAnchorInference
public import PosteriorEvidenceCompatibility
public import PosteriorNondegeneracy

/-! # First-hit and posterior inference on a single nested-sampling run

The physical row supplies the marked totals and the event index. The fitted
covariance uses the same initial anchors for the denominator and all numerators.
The following pivots take prior nonconstancy as their only variance hypothesis. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter
open scoped BoundedContinuousFunction
namespace NestedSampling
variable {d p : ℕ}

theorem completedPosterior_nonconstant_standardNormal (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {H : ℝ} (hH : 0 ≤ H) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => posteriorPivot M B f a n ω (completed n H)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 1) :=
  subsampledCompletedPosterior_standardNormal M B f hH a (posteriorContrastVariance_pos M f a hH hn)

theorem reportedPosterior_nonconstant_standardNormal (M : Model d) (B : AnchorBudget)
    (f : Fin p → Point d →ᵇ ℝ) {δ : ℝ} (hδ : 0 < δ) (a : Fin p → ℝ)
    (hn : ¬ ∃ c : ℝ, (fun x => ∑ i, a i * f i x) =ᵐ[M.prior] fun _ => c) :
    TendstoInDistribution (fun n ω => posteriorPivot M B f a n ω (stopIndex M.toSamplerData n ω δ))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  obtain ⟨t,ht,heq,-⟩ := exists_unique_evidenceCrossing M hδ
  exact subsampledReportedPosterior_standardNormal M B f hδ ht heq a
    (posteriorContrastVariance_pos M f a ht.le hn)

end NestedSampling
