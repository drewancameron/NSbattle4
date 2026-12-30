module

public import ParticleMenuCutPolygon
import FullObservationGaussian
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # A continuous path law from mixed record and cut evaluations

The covariance kernel is supplied by the driving analysis. Tightness
only uses the walk family and the envelope. G5.32 identifies the law
from all coordinate lists, including repetitions and strict moving cuts. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview

variable {d a p : ℕ} {H : ℝ} (M : Model d) (F : Fin a → RecordCutTest d)
    (K : ℝ → (Point d → ℝ) → ℝ → (Point d → ℝ) → ℝ)

/-- Freeze each strict cut at its own terminal time. -/
def menuCutCovMatrix (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
    Matrix (Fin p) (Fin p) ℝ :=
  fun j k => K (t j) ((F (i j)).test M (t j)) (t k) ((F (i k)).test M (t k))

def MenuCutEvaluations (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop :=
  ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
    (Q.map (pathEvaluation t i)).toMeasure = multivariateGaussian 0 (menuCutCovMatrix M F K t i)

namespace MenuCutEvaluations
variable {M F K} {Q R : ProbabilityMeasure (LimitPaths H (Fin a))}

theorem unique (hQ : MenuCutEvaluations M F K Q) (hR : MenuCutEvaluations M F K R)
    (hH : 0 ≤ H) : Q = R :=
  fixedPathLaw_ext hH fun p t i => Subtype.ext ((hQ p t i).trans (hR p t i).symm)

/-- Continuous linear observations, including integrated totals, have
the centered Gaussian distribution with their actual variance under Q. -/
theorem linear (hQ : MenuCutEvaluations M F K Q) (h₂ : MemLp id 2 Q.toMeasure)
    (D : LimitPaths H (Fin a) →L[ℝ] ℝ) :
    Q.toMeasure.map D = gaussianReal 0 (variance D Q.toMeasure).toNNReal := by
  refine gaussian_path_linear_of_evaluations Q h₂ ?_ D
  intro p t j b
  let μ := multivariateGaussian 0 (menuCutCovMatrix M F K t j)
  let L : StrongDual ℝ (EuclideanSpace ℝ (Fin p)) := ∑ r, b r • EuclideanSpace.proj r
  have hlin (x : EuclideanSpace ℝ (Fin p)) : L x = ∑ r, b r * x r := by
    simp [L, sum_apply, smul_eq_mul]
  have hmap : Q.toMeasure.map (fun w => ∑ r, b r * w (t r) (j r)) = μ.map L := by
    have h : Q.toMeasure.map (pathEvaluation t j) = μ := hQ p t j
    rw [← h, Measure.map_map L.continuous.measurable (continuous_pathEvaluation t j).measurable]
    exact congrArg (fun f => Q.toMeasure.map f) (funext fun w => (hlin (pathEvaluation t j w)).symm)
  refine ⟨(variance L μ).toNNReal, ?_⟩
  rw [hmap, IsGaussian.map_eq_gaussianReal, L.integral_comp_id_comm IsGaussian.integrable_id]
  simp only [μ, integral_id_multivariateGaussian, map_zero]

end MenuCutEvaluations

namespace AdaptiveRule
variable {M} {P : Type} (S : AdaptiveRule M) (W : WalkFamily M P)
    (E : S.Envelope H) (hsel : S.Selects W H)
include E hsel

/-- G5.31 controls every selected evaluation in the same row L² norm. -/
theorem menu_recordCut_eval_error (hH : 0 ≤ H) (F : Fin a → RecordCutTest d)
    (t : ClockInterval H) (i : Fin a) :
    RowL2 M (fun n ω => S.recordCutPolygonCoord F H n i ω t - S.recordCutValue F n ω t i) := by
  let Y := fun n ω => S.recordCutPolygonCoord F H n i ω t - S.recordCutValue F n ω t i
  obtain ⟨_, hi, ht⟩ := S.menu_recordCut_polygon_error W E hsel hH F
  have hm (n) : Measurable (Y n) :=
    (ContinuousMap.measurable_iff_eval.mp (S.measurable_recordCutPolygonCoord F H n i) t).sub
      (S.measurable_recordCutValue F n t i)
  have hd (n ω) : ‖Y n ω‖ ≤ pathSup H (S.recordCutValue F n ω - S.recordCutPolygon F H n ω) := by
    change ‖S.recordCutPolygonPath F H n ω t i - S.recordCutValue F n ω t i‖ ≤ _
    rw [norm_sub_rev]
    exact (norm_le_pi_norm (S.recordCutValue F n ω t - S.recordCutPolygonPath F H n ω t) i).trans
      (S.recordCut_error_le F hH n ω t)
  exact ⟨fun n => (hi n).mono' (hm n).aestronglyMeasurable (ae_of_all _ (hd n)),
    tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds ht (fun _ => lpNorm_nonneg)
      (fun n => lpNorm_mono_real (hi n) (hd n))⟩

/-- Mixed Gaussian evaluations of the original vector identify the
continuous polygon limit in the uniform topology. -/
theorem menu_recordCut_clt (hH : 0 ≤ H) (F : Fin a → RecordCutTest d)
    (K : ℝ → (Point d → ℝ) → ℝ → (Point d → ℝ) → ℝ)
    (hvec : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a),
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j =>
        S.recordCutValue F n ω (t j) (i j))) atTop id (runLaw M.toSamplerData)
        (multivariateGaussian 0 (menuCutCovMatrix M F K t i))) :
    ∃ Q : ProbabilityMeasure (LimitPaths H (Fin a)),
      TendstoInDistribution (S.recordCutPolygonPath F H) atTop id (runLaw M.toSamplerData)
        Q.toMeasure ∧ MenuCutEvaluations M F K Q ∧ MemLp id 2 Q.toMeasure := by
  let L (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      ProbabilityMeasure (EuclideanSpace ℝ (Fin p)) :=
    ⟨multivariateGaussian 0 (menuCutCovMatrix M F K t i), inferInstance⟩
  have hd (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) :
      TendstoInDistribution (fun n ω => WithLp.toLp 2 (fun j =>
        S.recordCutPolygonCoord F H n (i j) ω (t j))) atTop id (runLaw M.toSamplerData)
        (L p t i).toMeasure :=
    vector_clt_of_row_L2
      (x := fun n ω j => S.recordCutValue F n ω (t j) (i j))
      (y := fun n ω j => S.recordCutPolygonCoord F H n (i j) ω (t j))
      (hvec p t i) (fun n j => S.measurable_recordCutValue F n (t j) (i j))
      (fun n j => ContinuousMap.measurable_iff_eval.mp
        (S.measurable_recordCutPolygonCoord F H n (i j)) (t j))
      (fun j => S.menu_recordCut_eval_error W E hsel hH F (t j) (i j))
  obtain ⟨Q, hQ, hL⟩ := exists_vectorPathLaw_of_coordinate_limits hH (runLaw M.toSamplerData)
    (fun n ω i => S.recordCutPolygonCoord F H n i ω) (S.measurable_recordCutPolygonCoord F H)
    (S.menu_recordCut_tight W E hsel hH F) L hd
  exact ⟨Q, hQ, fun p t i => congrArg Subtype.val (hL p t i),
    S.menu_recordCut_limit_memLp W E hsel hH F hQ⟩

end AdaptiveRule
end ParticleReview
