module

public import ParticleAdaptiveRawCovariance
public import ParticleAdaptiveReportLaw

/-! # Gaussian evaluation laws for raw survivor tuning

The limit is specified without auxiliary clipping bounds. Only the
limiting law has moment identities in these statements. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview
variable {d a : ℕ} {M : Model d} {H c C κ : ℝ}
    {Q : ProbabilityMeasure (LimitPaths H (Fin a))}

/-- All finite evaluations of the continuous vector are jointly Gaussian.
The two terminal tests are frozen at their own observation times. -/
structure RawPhysicalEvaluations (M : Model d) (κ : ℝ) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  mean : ∀ (t : ClockInterval H) i, (∫ w, pathValue w t i ∂Q.toMeasure) = 0
  covariance : ∀ (s t : ClockInterval H) i j, covEntry Q.toMeasure pathValue s i t j =
    rawPhysicalCov M κ s (F i) t (F j)
  gaussian : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) (b : Fin p → ℝ),
    let q := ∑ u, ∑ v, b u * b v * rawPhysicalCov M κ (t u) (F (i u)) (t v) (F (i v))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ u, b u * w (t u) (i u)) = gaussianReal 0 q.toNNReal

/-- Signed evaluations of a common physical path, including degenerate
contrasts and repeated threshold reports. -/
structure RawReportLaw (M : Model d) (κ : ℝ) (F : Fin a → AdaptiveReport d H)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  physical : RawPhysicalEvaluations M κ (fun i => (F i).test M) Q
  mean : ∀ i, (∫ w, AdaptiveReport.evaluation F w i ∂Q.toMeasure) = 0
  second : ∀ i j, (∫ w, AdaptiveReport.evaluation F w i *
    AdaptiveReport.evaluation F w j ∂Q.toMeasure) = (F i).rawCov M κ (F j)
  gaussian : ∀ b : Fin a → ℝ,
    let v := ∑ i, ∑ j, b i * b j * (F i).rawCov M κ (F j)
    0 ≤ v ∧ Q.toMeasure.map (fun w => ∑ i, b i * AdaptiveReport.evaluation F w i) =
      gaussianReal 0 v.toNNReal

namespace RawBand
variable (h : RawBand M κ H c C)
include h

theorem physicalEvaluations {F : Fin a → PhysicalTest d} (hL : PhysicalEvaluations M c C κ F Q) :
    RawPhysicalEvaluations M κ F Q := by
  refine ⟨hL.mean,fun s t i j => (hL.covariance s t i j).trans
    (h.physicalCov_eq s.2 t.2 _ _),?_⟩
  intro p t i b
  have he (u v) := h.physicalCov_eq (t u).2 (t v).2 (F (i u)) (F (i v))
  simpa only [he] using hL.gaussian p t i b

theorem reportLaw {F : Fin a → AdaptiveReport d H} (hL : AdaptiveReportLaw M c C κ F Q) :
    RawReportLaw M κ F Q := by
  refine ⟨h.physicalEvaluations hL.physical,hL.mean,
    fun i j => (hL.second i j).trans (h.reportCov_eq _ _),?_⟩
  intro b
  simpa only [h.reportCov_eq] using hL.gaussian b

end RawBand
end ParticleReview
