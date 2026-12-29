module

public import ParticleAdaptivePhysicalTest

/-! # The Gaussian law for the physical mass and clock projections

Use a single continuous multiplication map. Repeating the unit cut in
the source list retains all cross-covariances, including initialization.
The Gaussian contrast formula allows singular covariances. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set NestedSampling
open scoped Topology
namespace ParticleReview
variable {d a : ℕ} {H c C : ℝ} (F : Fin a → PhysicalTest d)

def physicalProjection (w : LimitPaths H (Fin a)) : LimitPaths H (Fin a) where
  toFun t i := (F i).weight t * w t i
  continuous_toFun := continuous_pi fun i =>
    ((F i).continuous_weight.comp continuous_subtype_val).mul ((continuous_apply i).comp w.continuous)

theorem continuous_physicalProjection : Continuous (physicalProjection (H := H) F) := by
  apply ContinuousMap.continuous_of_continuous_uncurry
  apply continuous_pi
  intro i
  change Continuous (fun p : LimitPaths H (Fin a) × ClockInterval H => (F i).weight p.2 * p.1 p.2 i)
  exact ((F i).continuous_weight.comp (continuous_subtype_val.comp continuous_snd)).mul (by fun_prop)

/-- Joint evaluation laws on the selected time interval, for arbitrary
deterministic linear combinations with repeated entries or times. -/
structure PhysicalEvaluations (M : Model d) (c C κ : ℝ) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a))) : Prop where
  mean : ∀ (t : ClockInterval H) i, (∫ w, pathValue w t i ∂Q.toMeasure) = 0
  covariance : ∀ (s t : ClockInterval H) i j, covEntry Q.toMeasure pathValue s i t j =
    physicalCov M c C κ s (F i) t (F j)
  gaussian : ∀ (p : ℕ) (t : Fin p → ClockInterval H) (i : Fin p → Fin a) (b : Fin p → ℝ),
    let q := ∑ u, ∑ v, b u * b v * physicalCov M c C κ (t u) (F (i u)) (t v) (F (i v))
    0 ≤ q ∧ Q.toMeasure.map (fun w => ∑ u, b u * w (t u) (i u)) = gaussianReal 0 q.toNNReal

theorem physicalEvaluations_of_recordCut (M : Model d) (κ : ℝ) (hc : 0 < c)
    (hcC : c ≤ C) (hH : 0 ≤ H) (F : Fin a → PhysicalTest d)
    (Q : ProbabilityMeasure (LimitPaths H (Fin a)))
    (hL : RecordCutEvaluations M c C κ (fun i => (F i).basis) Q) :
    PhysicalEvaluations M c C κ F (Q.map (physicalProjection F)) := by
  let g := physicalProjection (H := H) F
  have hg : Measurable g := (continuous_physicalProjection F).measurable
  have he (s : ClockInterval H) (i : Fin a) : Measurable (fun w : LimitPaths H (Fin a) => w s i) :=
    (measurable_pi_apply i).comp (ContinuousMap.measurable_eval s)
  constructor
  · intro t i
    have hz := integral_pathValue_recordCut_eq_zero M κ hc hcC _ hH Q hL t i
    simp only [pathValue,dite_eq_left t.2] at hz ⊢
    rw [ProbabilityMeasure.toMeasure_map,integral_map hg.aemeasurable (he t i).aestronglyMeasurable]
    change (∫ w, (F i).weight t * w t i ∂Q.toMeasure) = _
    rw [integral_const_mul,hz,mul_zero]
  · intro s t i j
    have hk := covEntry_of_recordCut_evaluations M κ hc hcC _ hH Q hL s t i j
    simp only [covEntry,pathValue,dite_eq_left s.2,dite_eq_left t.2] at hk ⊢
    rw [ProbabilityMeasure.toMeasure_map,
      integral_map (f := fun w : LimitPaths H (Fin a) => w s i * w t j) hg.aemeasurable
        ((he s i).mul (he t j)).aestronglyMeasurable,
      integral_map hg.aemeasurable (he s i).aestronglyMeasurable,
      integral_map hg.aemeasurable (he t j).aestronglyMeasurable,
      physicalCov,← hk]
    simp only [g,physicalProjection,ContinuousMap.coe_mk,integral_const_mul]
    simp_rw [show ∀ x y : ℝ, (F i).weight s * x * ((F j).weight t * y) =
      ((F i).weight s * (F j).weight t) * (x*y) from fun x y => by ring, integral_const_mul]
    ring
  · intro p t i b q
    let a' := fun u => b u * (F (i u)).weight (t u)
    have h := gaussian_linear_of_recordCut_evaluations M κ hc hcC _ hH Q hL t i a'
    have hq : q = ∑ u, ∑ v, a' u * a' v *
        recordCutCovMatrix M c C κ (fun j => (F j).basis) t i u v := by
      apply Finset.sum_congr rfl
      intro u _
      apply Finset.sum_congr rfl
      intro v _
      simp only [recordCutCovMatrix,oracleXiCovMatrix,physicalCov,a']
      ring
    have hm : Measurable (fun w : LimitPaths H (Fin a) => ∑ u, b u * w (t u) (i u)) :=
      Finset.measurable_sum _ fun u _ => (he (t u) (i u)).const_mul _
    rw [hq,ProbabilityMeasure.toMeasure_map,Measure.map_map hm hg]
    simpa only [Function.comp_def,g,physicalProjection,ContinuousMap.coe_mk,a',mul_assoc] using h

end ParticleReview
