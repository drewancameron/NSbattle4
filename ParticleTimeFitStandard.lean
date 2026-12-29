module

public import ParticleTimePilotRows
import StoppingPath

/-! # Standardization with an estimated center and variance on the same row

The limiting measure can be any probability law. Only its fitted variance
limit needs to be strictly positive. Division by a zero fitted standard
deviation follows the usual real division convention on finite rows.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Joint use of a consistent centering and variance fit preserves the
shape of the limiting law after deterministic standardization. -/
theorem time_fit_standard {Q : Measure ℝ} [IsProbabilityMeasure Q]
    {X Y Z : ∀ n, Noise M.toSamplerData n → ℝ} {b v : ℝ}
    (hv : 0 < v) (hX : TendstoInDistribution X atTop id (runLaw M.toSamplerData) Q)
    (hYm : ∀ n, Measurable (Y n)) (hZm : ∀ n, Measurable (Z n))
    (hY : Tendsto (fun z => Y z.1 z.2) (probabilityRows M) (𝓝 b))
    (hZ : Tendsto (fun z => Z z.1 z.2) (probabilityRows M) (𝓝 v)) :
    TendstoInDistribution (fun n ω => (X n ω - Y n ω) / Real.sqrt (Z n ω))
      atTop (fun x => (x - b) / Real.sqrt v) (runLaw M.toSamplerData) Q := by
  let R n ω := (Real.sqrt (Z n ω))⁻¹
  have hR : Tendsto (fun z => R z.1 z.2) (probabilityRows M) (𝓝 (Real.sqrt v)⁻¹) :=
    hZ.sqrt.inv₀ (Real.sqrt_pos.mpr hv).ne'
  rw [probabilityRows_iff] at hY hR
  have hc : TendstoInDistribution (fun n ω => X n ω - Y n ω) atTop (fun x => x - b)
      (runLaw M.toSamplerData) Q :=
    continuous_comp_slutsky_rows (Y := Y) (c := b) (g := fun p : ℝ × ℝ => p.1 - p.2)
      (by fun_prop) hX hYm hY
  simp only [div_eq_mul_inv]
  exact continuous_comp_slutsky_rows (Y := R) (c := (Real.sqrt v)⁻¹)
    (g := fun p : ℝ × ℝ => p.1 * p.2)
    (by fun_prop) hc (fun n => (hZm n).sqrt.inv) hR

end ParticleReview.Shrinking
