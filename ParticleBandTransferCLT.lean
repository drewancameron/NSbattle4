module

public import ParticleLateTransferLaw
public import ParticleMeshCharApprox
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Passage from the Gaussian prefix limits to a late statistic

Only probability estimates are needed for the approximation on the
original sample space. The final statistic need not have bounded moments. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking

theorem band_gaussian_transfer {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {X : ∀ n, Ω n → ℝ} {Z : ℕ → ∀ n, Ω n → ℝ} {v : ℕ → ℝ} {V : ℝ}
    (hm : ∀ n, Measurable (X n)) (hm' : ∀ l n, Measurable (Z l n))
    (hclose : ∀ ε : ℝ, 0 < ε → ∀ᶠ l in atTop, ∀ᶠ n in atTop,
      (μ n).real {ω | ε ≤ |X n ω - Z l n ω|} ≤ ε)
    (hd : ∀ l, TendstoInDistribution (Z l) atTop id μ (gaussianReal 0 (v l).toNNReal))
    (hv : ∀ l, 0 ≤ v l) (ht : Tendsto v atTop (𝓝 V)) :
    TendstoInDistribution X atTop id μ (gaussianReal 0 V.toNNReal) := by
  apply TendstoInDistribution.of_tendsto_charFun (fun n => (hm n).aemeasurable) aemeasurable_id
  intro u
  refine late_limit (fun l => (hd l).tendsto_charFun u) ?_ ?_
  · simp_rw [Measure.map_id,charFun_centered _ (hv _) u,
      charFun_centered _ (ge_of_tendsto' ht hv) u]
    exact Complex.continuous_ofReal.continuousAt.tendsto.comp
      (Real.continuous_exp.continuousAt.tendsto.comp (ht.const_mul _))
  intro ε hε
  have hpos : 0 < |u| + 2 := by positivity
  have he := div_pos hε hpos
  filter_upwards [hclose _ he] with l hl
  filter_upwards [hl] with n hn
  rw [dist_eq_norm,charFun_row (hm n).aemeasurable,charFun_row (hm' l n).aemeasurable]
  have key := meshPhase_integral_sub_le (hm n) (hm' l n) (W := fun _ => 1)
    measurable_const (by simp) u he hn
  rw [← add_mul,mul_div_cancel₀ _ hpos.ne'] at key
  simpa only [mul_one,meshPhase] using key

end ParticleReview.Shrinking
