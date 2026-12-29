module

public import Mathlib.MeasureTheory.Function.ConvergenceInDistribution
public import Mathlib.Probability.Distributions.Gaussian.Real
import Mathlib.Tactic.Linarith

/-! # A centered nondegenerate Gaussian gives equal limiting tails

At an exact cutoff the finite rows can have an atom at zero. The closed
half-line is a continuity set of the limiting distribution. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter
open scoped Topology NNReal
namespace ParticleReview

private theorem gaussian_half {v : ℝ≥0} (hv : 0 < v) :
    (gaussianReal 0 v).real (Iic 0) = 1 / 2 := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv.ne'
  have hneg : (gaussianReal 0 v).map (fun x => -x) = gaussianReal 0 v := by
    rw [gaussianReal_map_neg, neg_zero]
  have hpre : (fun x : ℝ => -x) ⁻¹' Iic 0 = Ici 0 := by ext; simp
  have he := congrArg (fun m : Measure ℝ => m.real (Iic 0)) hneg
  change ((gaussianReal 0 v).map (fun x => -x)).real (Iic 0) = _ at he
  rw [measureReal_def, Measure.map_apply measurable_neg measurableSet_Iic, hpre] at he
  change (gaussianReal 0 v).real (Ici 0) = (gaussianReal 0 v).real (Iic 0) at he
  rw [← measureReal_congr Ioi_ae_eq_Ici, ← compl_Iic,
    probReal_compl_eq_one_sub measurableSet_Iic] at he
  linarith

/-- Probability of a nonpositive observation at a nondegenerate centered
Gaussian limit. The probability spaces may vary with the row. -/
theorem half_of_gaussian_limit {Ω : ℕ → Type*} {m : ∀ n, MeasurableSpace (Ω n)}
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {v : ℝ≥0}
    (h : TendstoInDistribution X atTop id μ (gaussianReal 0 v)) (hv : 0 < v) :
    Tendsto (fun n => (μ n).real {ω | X n ω ≤ 0}) atTop (𝓝 (1/2 : ℝ)) := by
  have : NullSingletonClass (gaussianReal 0 v) := nullSingletonClass_gaussianReal hv.ne'
  have hb : ((gaussianReal 0 v).map id) (frontier (Iic 0)) = 0 := by
    rw [Measure.map_id, frontier_Iic, measure_singleton]
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  change Tendsto (fun n => (μ n).map (X n) (Iic 0)) atTop
    (𝓝 (((gaussianReal 0 v).map id) (Iic 0))) at ht
  rw [Measure.map_id] at ht
  rw [← gaussian_half hv]
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr
  intro n
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Iic]
  rfl

end ParticleReview
