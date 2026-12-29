module

public import Mathlib.Probability.CDF
import Mathlib.Topology.Order.IntermediateValue

/-! # Summing the interval bounds over a deterministic probability grid

For an atomless comparison law each interval splits into finitely many
cells of probability at most η. The drops of the profile telescope.
Neither the grid nor the error allowance depends on the target or row. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Topology
namespace ParticleReview.Shrinking
variable {ν : Measure ℝ} [IsProbabilityMeasure ν] [NullSingletonClass ν]

theorem band_Iio_cdf (ν : Measure ℝ) [IsProbabilityMeasure ν] [NullSingletonClass ν] (a : ℝ) :
    ν.real (Iio a) = cdf ν a := by
  rw [cdf_eq_real, measureReal_congr Iio_ae_eq_Iic]

private theorem band_cdf_continuous (ν : Measure ℝ) [IsProbabilityMeasure ν]
    [NullSingletonClass ν] : Continuous (cdf ν) := by
  refine continuous_iff_continuousAt.mpr fun y => ?_
  rw [(cdf ν).mono.continuousAt_iff_leftLim_eq_rightLim, (cdf ν).rightLim_eq]
  have h := (cdf ν).measure_singleton y
  rw [measure_cdf, measure_singleton, eq_comm, ENNReal.ofReal_eq_zero, sub_nonpos] at h
  exact le_antisymm ((cdf ν).mono.leftLim_le le_rfl) h

/-- A uniform increment bound on small cells implies the same bound over
any fixed interval. The additive error can be shared over the finite grid. -/
theorem band_grid_sum {α : Type*} (ok : α → Prop) (e f : ℕ → α → ℝ → ℝ)
    {η : ℝ} (hη : 0 < η)
    (hcell : ∀ a b : ℝ, a ≤ b → ν.real (Iio b) - ν.real (Iio a) ≤ η →
      ∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ A, ok A →
        |e n A b - e n A a| < η * (f n A a - f n A b) + ε)
    (a b : ℝ) (hab : a ≤ b) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ A, ok A → |e n A b - e n A a| < η * (f n A a - f n A b) + ε := by
  simp only [band_Iio_cdf] at hcell
  obtain ⟨k,hk⟩ := exists_nat_gt ((cdf ν b - cdf ν a) / η)
  have hb := ((div_lt_iff₀ hη).mp hk).le
  clear hk
  induction k generalizing a ε with
  | zero =>
    rw [Nat.cast_zero,zero_mul] at hb
    exact hcell a b hab (hb.trans hη.le) ε he
  | succ k ih =>
    by_cases hs : cdf ν b - cdf ν a ≤ η
    · exact hcell a b hab hs ε he
    obtain ⟨c,hc,heq⟩ := intermediate_value_Icc hab (band_cdf_continuous ν).continuousOn
      (show cdf ν a + η ∈ Icc (cdf ν a) (cdf ν b) from
        ⟨le_add_of_nonneg_right hη.le,by linarith only [hs]⟩)
    rw [Nat.cast_succ, add_mul, one_mul] at hb
    have hr : cdf ν b - cdf ν c ≤ k * η := by linarith only [heq,hb]
    filter_upwards [hcell a c hc.1 (by linarith only [heq]) _ (half_pos he),
      ih c hc.2 _ (half_pos he) hr] with n hl hu A hA
    apply lt_of_le_of_lt (abs_sub_le _ (e n A c) _)
    linarith only [hl A hA, hu A hA]

end ParticleReview.Shrinking
