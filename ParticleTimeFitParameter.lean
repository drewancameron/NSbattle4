module

public import ParticleTimeFitData
public import ParticleTimeFitIdentity

/-! # Fitting the parameters of the time distribution

The observed mass is positive on every stream. If the earlier minimum
likelihood equals one, the pilot is zero and Lean's convention
`Real.log 0 = 0` gives a log coefficient of zero on that row. The
limiting coefficient is strictly positive. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Log mass, log peak coefficient and the fitted Gaussian standard
deviation. The third coordinate is used only at the critical dimension. -/
def timeFitEstimate (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ × ℝ × ℝ :=
  (Real.log (timeFitMass M δ n ω).val, Real.log (timePilot M δ n ω),
    if (d:ℝ) = 4*M.b then Real.sqrt (timeFitEvidence M δ n ω) else 0)

theorem measurable_timeFitEstimate (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (timeFitEstimate M δ n) := by
  have hm := (measurable_timeFitMass M δ n).subtype_val.log
  have hc := (measurable_timePilot M δ n).log
  unfold timeFitEstimate
  by_cases h : (d:ℝ) = 4*M.b
  · simp only [ite_eq_left h]
    exact hm.prodMk (hc.prodMk (measurable_timeFitEvidence M δ n).sqrt)
  · simp only [ite_eq_right h]
    exact hm.prodMk (hc.prodMk measurable_const)

/-- All three fitted parameters converge together on the original row.
Only the limiting values need to be in the continuity domain of the log. -/
theorem timeFitEstimate_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto (fun z => timeFitEstimate M δ z.1 z.2) (probabilityRows M)
      (𝓝 (timeFitParameter M x ρ)) := by
  have hm := (tendsto_subtype_rng.mp (timeFitMass_limit M hδ hr hρ)).log (meshMass_pos M hr).ne'
  have hc := (timePilot_limit M hx hδ (mesh_tolerance_zero hρ)).log
    (meshPeakCoefficient_pos M x).ne'
  unfold timeFitEstimate timeFitParameter
  by_cases h : (d:ℝ) = 4*M.b
  · simp only [ite_eq_left h]
    exact hm.prodMk_nhds (hc.prodMk_nhds (timeFitEvidence_limit M hδ hρ).sqrt)
  · simp only [ite_eq_right h]
    exact hm.prodMk_nhds (hc.prodMk_nhds tendsto_const_nhds)

end ParticleReview.Shrinking
