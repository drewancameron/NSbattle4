module

public import ParticleModerateEndpoint

/-! # Polynomial tolerances above the mesh with a diverging peak displacement

For the tolerance `N^(-α)` with `α (1 + 2p) < 1` and `p = 2b/d`, the
population times the tolerance and the population times the tolerance
raised to `1 + 2p` both diverge. The second quantity is the squared
ratio of `δ^(1+p)` to the band width `sqrt(δ/N)`. Only these
deterministic rates are proved here. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem band_polynomial_population_pos (n : ℕ) : 0 < population n := by
  unfold population
  positivity

private theorem band_polynomial_power {N : ℝ} (hN : 0 < N) (α c : ℝ) :
    N * (1 / N^α)^c = N^(1 - α*c) := by
  rw [one_div,Real.inv_rpow (Real.rpow_nonneg hN.le _),← Real.rpow_mul hN.le,
    Real.rpow_sub hN,Real.rpow_one,div_eq_mul_inv]

/-- An admissible exponent exists for every model. -/
theorem band_polynomial_exists : ∃ α : ℝ, 0 < α ∧ α * (1 + 2 * peakExponent M) < 1 := by
  have hp := peakExponent_pos M
  have hq : 0 < 1 + 2 * peakExponent M := by positivity
  refine ⟨1 / (2 * (1 + 2 * peakExponent M)),by positivity,?_⟩
  rw [one_div,mul_inv,mul_assoc,inv_mul_cancel₀ hq.ne']
  norm_num

/-- The tolerance `N^(-α)` is positive, tends to zero and lies above the
population mesh, and `N δ^(1+2p)` diverges. -/
theorem band_polynomial {α : ℝ} (hα : 0 < α) (hb : α * (1 + 2 * peakExponent M) < 1) :
    let δ := fun n => 1 / (population n)^α
    (∀ n, 0 < δ n) ∧ Tendsto δ atTop (𝓝 0) ∧
      Tendsto (fun n => population n * δ n) atTop atTop ∧
      Tendsto (fun n => population n * (δ n)^(1 + 2 * peakExponent M)) atTop atTop := by
  intro δ
  have hp := peakExponent_pos M
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hα1 : 0 < 1 - α * 1 := by nlinarith
  have hα2 : 0 < 1 - α * (1 + 2 * peakExponent M) := sub_pos.mpr hb
  refine ⟨fun n => ?_,?_,?_,?_⟩
  · exact one_div_pos.mpr (Real.rpow_pos_of_pos (band_polynomial_population_pos n) α)
  · exact tendsto_const_nhds.div_atTop ((tendsto_rpow_atTop hα).comp hN)
  · refine ((tendsto_rpow_atTop hα1).comp hN).congr fun n => ?_
    have h := band_polynomial_power (band_polynomial_population_pos n) α 1
    rw [Real.rpow_one] at h
    exact h.symm
  · refine ((tendsto_rpow_atTop hα2).comp hN).congr fun n => ?_
    exact (band_polynomial_power (band_polynomial_population_pos n) α _).symm

end ParticleReview.Shrinking
