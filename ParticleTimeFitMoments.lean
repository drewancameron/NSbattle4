module

public import ParticleTimeFitData
public import ParticleTimeFitTable

/-! # Observable bias and variance fits for uncorrected time

Both fits concern the signed error N^p times fluid time minus observed
time. The rank law is a model-dependent table. Its argument and the
peak coefficient come from the same run as the G3 evidence variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ} {x : Point d} {ρ : ℝ}

theorem timeFit_power_le (hdim : 4*M.b ≤ (d:ℝ)) : peakExponent M ≤ 1 := by
  have hd : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  exact (div_le_iff₀ hd).mpr (by linarith only [hdim,hd])

/-- Estimated scaled bias with the sign t minus K/N. -/
def meshFitBias (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let u := timeFitMass M δ n ω
  timePilot M δ n ω * ((timeRankTable M (peakExponent_pos M) u).1 -
    u.val^(peakExponent M) / (peakExponent M + 1))

/-- Estimated variance on the N^p scale. -/
def meshFitVariance (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  let u := timeFitMass M δ n ω
  (timePilot M δ n ω)^2 * (timeRankTable M (peakExponent_pos M) u).2.2 +
    if (d:ℝ) = 4*M.b then timeFitEvidence M δ n ω else 0

theorem measurable_meshFitBias (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (meshFitBias M δ n) := by
  have h := (timeRankTable_continuous M (peakExponent_pos M)
    (timeFit_power_le M hdim)).measurable.comp (measurable_timeFitMass M δ n)
  exact (measurable_timePilot M δ n).mul (h.fst.sub
    (((measurable_timeFitMass M δ n).subtype_val.pow_const (peakExponent M)).div_const _))

theorem measurable_meshFitVariance (hdim : 4*M.b ≤ (d:ℝ)) (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (meshFitVariance M δ n) := by
  have h := (timeRankTable_continuous M (peakExponent_pos M)
    (timeFit_power_le M hdim)).measurable.comp (measurable_timeFitMass M δ n)
  refine (((measurable_timePilot M δ n).pow_const 2).mul h.snd.snd).add ?_
  by_cases hd : (d:ℝ) = 4*M.b
  · simp only [hd,↓reduceIte]
    exact measurable_timeFitEvidence M δ n
  · simp only [hd,↓reduceIte]
    exact measurable_const

private theorem table_limit (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hdim : 4*M.b ≤ (d:ℝ)) :
    Tendsto (fun z => timeRankTable M (peakExponent_pos M) (timeFitMass M δ z.1 z.2))
      (probabilityRows M)
      (𝓝 (timeRankTable M (peakExponent_pos M) ⟨ρ*M.evidence,meshMass_pos M hr⟩)) :=
  ((timeRankTable_continuous M (peakExponent_pos M) (timeFit_power_le M hdim)).tendsto _).comp
    (timeFitMass_limit M hδ hr hρ)

theorem meshFitBias_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hdim : 4*M.b ≤ (d:ℝ)) :
    Tendsto (fun z => meshFitBias M δ z.1 z.2) (probabilityRows M)
      (𝓝 (∫ a, a ∂(meshEndpointLaw M x hr : Measure ℝ))) := by
  rw [(meshEndpointLaw_moments M x hr hdim).2.1]
  have hc := timePilot_limit M hx hδ (mesh_tolerance_zero hρ)
  have hu := (timePilot_mesh_mass M hδ hρ).rpow_const (Or.inr (peakExponent_pos M).le)
  have ha := (table_limit M hδ hr hρ hdim).fst_nhds
  exact hc.mul (ha.sub (hu.div_const (peakExponent M + 1)))

theorem meshFitVariance_limit (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hr : 0 < ρ)
    (hρ : Tendsto (fun n => population n * δ n) atTop (𝓝 ρ)) (hdim : 4*M.b ≤ (d:ℝ)) :
    Tendsto (fun z => meshFitVariance M δ z.1 z.2) (probabilityRows M)
      (𝓝 (variance id (meshEndpointLaw M x hr : Measure ℝ))) := by
  rw [(meshEndpointLaw_moments M x hr hdim).2.2]
  have hc := timePilot_limit M hx hδ (mesh_tolerance_zero hρ)
  have hv := (hc.pow 2).mul (table_limit M hδ hr hρ hdim).snd_nhds.snd_nhds
  have he : Tendsto (fun z => if (d:ℝ) = 4*M.b then timeFitEvidence M δ z.1 z.2 else 0)
      (probabilityRows M) (𝓝 (if (d:ℝ) = 4*M.b then lateVariance M / M.evidence^2 else 0)) := by
    by_cases hd : (d:ℝ) = 4*M.b
    · simp only [hd,↓reduceIte]
      exact timeFitEvidence_limit M hδ hρ
    · simp only [hd,↓reduceIte]
      exact tendsto_const_nhds
  exact hv.add he

end ParticleReview.Shrinking
