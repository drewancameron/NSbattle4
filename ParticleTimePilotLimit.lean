module

public import ParticleTimePilot
public import ParticleTimePilotRows

/-! # Consistency of the observed coefficient and the final assigned mass

At the pilot hit the relative cutoff and assigned mass have the same
strictly positive limit. The likelihood deficit at that maximum therefore
estimates the peak coefficient without using any recorded ranks. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {ρ : ℝ}

/-- Consistency of the pilot for any shrinking positive tolerance. -/
theorem timePilot_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    Tendsto (fun z => timePilot M δ z.1 z.2) (probabilityRows M) (𝓝 (meshPeakCoefficient M x)) := by
  let τ := timePilotTolerance δ
  let K := fun (z : Σ n, Noise M.toSamplerData n) => stopIndex M.toSamplerData z.1 z.2 (τ z.1)
  let q := fun z => currentMass M z.1 z.2 (K z)
  let v := fun z => remainingWeight z.1 (K z)
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  obtain ⟨hτ,h0,hbig⟩ := timePilot_scale hδ hd
  have hq : Tendsto (fun z => q z / τ z.1) (probabilityRows M) (𝓝 M.evidence) := by
    rw [probabilityRows_real_iff]
    exact gaussian_stop_cutoff_relative M hτ h0 hbig
  have hv : Tendsto (fun z => v z / τ z.1) (probabilityRows M) (𝓝 M.evidence) :=
    probabilityRows_weight M hτ h0
  have hp : ∀ᶠ z in probabilityRows M, 0 < q z := by
    filter_upwards [hq.eventually_const_lt hz] with z h
    exact (div_pos_iff_of_pos_right (hτ z.1)).mp h
  have hq0 : Tendsto q (probabilityRows M) (𝓝[>] 0) := by
    refine tendsto_nhdsWithin_iff.mpr ⟨?_,hp⟩
    have h := hq.mul (h0.comp (probabilityRows_atTop M))
    rw [mul_zero] at h
    exact h.congr fun z => div_mul_cancel₀ _ (hτ z.1).ne'
  have hqv : Tendsto (fun z => q z / v z) (probabilityRows M) (𝓝 1) := by
    have h := hq.div hv hz.ne'
    rw [div_self hz.ne'] at h
    exact h.congr fun z => div_div_div_cancel_right₀ (hτ z.1).ne' _ _
  have hpk : Tendsto (fun y => (1 - M.likelihoodMass y) / y^(peakExponent M))
      (𝓝[>] 0) (𝓝 (meshPeakCoefficient M x)) := meshPeak_ellipsoid M hx
  have h := (hpk.comp hq0).mul (hqv.rpow_const (Or.inr (peakExponent_pos M).le))
  rw [Real.one_rpow, mul_one] at h
  refine h.congr' ?_
  filter_upwards [hp] with z hz'
  have hv' : 0 < v z := exp_pos _
  change (1 - M.likelihoodMass (q z)) / (q z)^(peakExponent M) *
    (q z / v z)^(peakExponent M) = (1 - timeTravelMin M z.1 z.2 (K z)) / (v z)^(peakExponent M)
  rw [timeTravelMin_eq_likelihoodMass, Real.div_rpow hz'.le hv'.le]
  change _ = (1 - M.likelihoodMass (q z)) / (v z)^(peakExponent M)
  field_simp

/-- The assigned mass at a positive mesh ratio estimates the deterministic
argument of the rank law after multiplication by the population. -/
theorem timePilot_mesh_mass (hδ : ∀ n, 0 < δ n)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) :
    Tendsto (fun z => population z.1 * remainingWeight z.1
      (stopIndex M.toSamplerData z.1 z.2 (δ z.1))) (probabilityRows M) (𝓝 (ρ * M.evidence)) := by
  refine ((hρ.comp (probabilityRows_atTop M)).mul
    (probabilityRows_weight M hδ (mesh_tolerance_zero hρ))).congr ?_
  intro z
  simp only [Function.comp_apply, mul_assoc, mul_div_cancel₀ _ (hδ z.1).ne']

end ParticleReview.Shrinking
