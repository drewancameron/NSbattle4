module

public import ParticleTimeTravelHorizon
public import ParticleTimeTravelPrefix
public import ParticleTimeTravelMesh

/-! # From single-epoch estimates to a tail for the original strict hit

The input consists of three conditional one-epoch probability estimates,
a local geometric witness for each terminal label, and an aggregate
estimate on separated points in the unit ball. The exceptional set in
the conclusion is independent of all prefix and terminal-label choices.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Local inputs for a single population. The geometry need hold only
almost surely and on prefixes which still precede the actual hit. -/
structure TravelEpoch (δ : ℝ) (n l : ℕ) (R u γ : ℝ) where
  F : Filtration ℕ (inferInstance : MeasurableSpace (Noise M.toSamplerData n))
  G : ℕ → Noise M.toSamplerData n → ℝ
  D : ℕ → Noise M.toSamplerData n → ℝ
  inputs : TravelPrefixInputs (runLaw M.toSamplerData n) F
    (fun ω => stopIndex M.toSamplerData n ω δ) l G D R γ
  support : ∀ᵐ ω ∂runLaw M.toSamplerData n, ∀ i, l*(i+1) < stopIndex M.toSamplerData n ω δ →
    0 ≤ G i ω ∧ 0 ≤ D i ω ∧ TimeTravelStep M ω l i R u (G i ω) (D i ω)

/-- A finite-population estimate. The bound does not require independence
between epochs or a maximum number of epochs. -/
theorem time_travel_epoch {n l : ℕ} {δ R u L Q γ h : ℝ}
    {z : Point d} (hz : M.V z = 0) (hl₀ : 0 < l)
    (hR : 0 ≤ R) (hu : 0 < u) (hγ : 0 < γ) (hh : 0 < h)
    (hl : 8*R ≤ L*u) (hL : 1 ≤ L) (hQ : 1 ≤ Q)
    (ha : TimeSeparationAggregate d (2*L+2) Q)
    (E : TravelEpoch M δ n l R u γ) :
    (runLaw M.toSamplerData n).real {ω |
      timeTravelFactor l R u h (h*(1+γ⁻¹)) L Q ‖z‖ *
        (1 + timeEnergyMax M (fun y => ‖y‖) n ω 0) <
          (stopIndex M.toSamplerData n ω δ:ℝ)} ≤ 3 * exp (-h) := by
  obtain ⟨A,_,hp,he⟩ := time_travel_prefix (runLaw M.toSamplerData n) E.F
    (fun ω => stopIndex M.toSamplerData n ω δ) l E.G E.D R γ hγ E.inputs h hh
  refine le_trans (ENNReal.toReal_mono (measure_ne_top _ _) (measure_mono_ae ?_)) hp
  filter_upwards [E.support] with ω hω
  intro ha'
  by_contra ho
  have hb := he ω ho
  exact ha'.not_ge (time_travel_horizon M ω (G := fun i => E.G i ω)
    (D := fun i => E.D i ω) hz hl₀ hR hu hh.le (by positivity : 0 ≤ h*(1+γ⁻¹))
    hl hL hQ ha (fun i hi => ⟨(hω i hi).1,(hω i hi).2.1⟩)
    (fun i hi => (hω i hi).2.2) (fun j hj => (hb j hj).1) (fun j hj => (hb j hj).2))

end ParticleReview.Shrinking
