module

public import ParticleGrowingResidualBound
import RecordCutSupMoments
import SimplexL2

/-! # Scalar weak limits inherit the polygon means

The first-moment transfer at one time only needs a uniform second
moment. Portmanteau gives an integrable limit without any Gaussian or
centering hypothesis. The row laws can vary with the batch widths. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Growing.Wide
variable {d : ℕ} {M : Model d}

theorem polygon_mean_limit (S : RefreshSchedule M) (K : ∀ n, Width n)
    (hp : Tendsto (fun n => fraction (K n)) atTop (𝓝 0)) (hrev : S.Reversible)
    {t : ℝ} (ht : 0 ≤ t) {f : Point d → ℝ} (hf : Measurable f) (bf : ∀ x, |f x| ≤ 1)
    {Q : Measure ℝ} [IsProbabilityMeasure Q]
    (hQ : TendstoInDistribution (fun n ω => polygon S (K n) ω t f)
      atTop id (fun n => runLaw M (K n)) Q) :
    Tendsto (fun n => ∫ ω, polygon S (K n) ω t f ∂runLaw M (K n))
      atTop (𝓝 (∫ x, x ∂Q)) := by
  let : ∀ n, MeasurableSpace (Noise M (K n)) := fun n => inferInstance
  obtain ⟨C,_,hC⟩ := polygon_moment S K hp hrev ht
  refine (integral_tendsto_of_dist_and_row_sq_bound hQ (B := C^2) ?_).2
  intro n
  obtain ⟨hm,hl⟩ := hC n t ⟨ht,le_rfl⟩ hf bf
  refine ⟨hm.integrable_sq,?_⟩
  rw [← lpNorm_two_sq_eq_integral_sq _ (measurable_polygon S (K n) t hf)]
  exact pow_le_pow_left₀ lpNorm_nonneg (hl.trans_eq (mul_one C)) 2

end ParticleReview.Growing.Wide
