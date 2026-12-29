module

public import ParticleBandOffset
public import ParticleBandInterior

/-! # Conditional law for a thin strip at a fixed offset

The two ends of the strip have the same limiting clearance
probability at a continuity point of the cutoff law. It suffices
to approximate the lower clearance event on fixed prefixes. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Set Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t w : ℕ → ℝ} {τ ε : ℝ} {x : Point d}
  {A : ℕ → Set (Point d)}

/-- A cutoff limit and a prefix approximation at the left edge imply
a live absence limit for a strip of fixed positive entrance budget.
Both inputs are supplied in `ParticleBandStripLimit`. -/
theorem band_strip_of_cutoff (hx : M.V x = 0) (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (hbig : Tendsto (fun n => population n * δ n) atTop atTop)
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (D : ℝ) (hτ : 0 < τ) {ν : Measure ℝ} [IsProbabilityMeasure ν] (hν : ν {D} = 0)
    (h : TendstoInDistribution (fun n ω =>
      (currentMass M n ω (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) /
        bandWidth n (t n)) atTop id (runLaw M.toSamplerData) ν)
    (hE : FinePrefix M (fun n => {ω | currentMass M n ω
      (stopIndex M.toSamplerData n ω (δ n)) < r (t n) + D * bandWidth n (t n)})) :
    Tendsto (fun n => bandAbsent M δ n (bandStrip M δ t (fun _ => D) τ n)) atTop
      (𝓝 (ν.real (Iio D) + exp (-(fineRate M x * τ)) * (1 - ν.real (Iio D)))) := by
  let w : ℕ → ℝ := fun _ => D
  have hw : Tendsto (fun n => w n * bandWidth n (t n) / r (t n)) atTop (𝓝 0) :=
    band_offset_relative M hδ hd hbig ht D
  have hs := bandStrip_support M hδ hd hbig ht hw τ
  have hb := bandStrip_budget M hδ hd hbig ht hw hτ
  have htau : Tendsto (fun n => bandBudget M δ n (bandStrip M δ t w τ n)) atTop (𝓝 τ) :=
    tendsto_const_nhds.congr' (hb.mono fun _ hn => hn.symm)
  obtain ⟨hl,hu⟩ := band_offset_pair M hδ hd hbig ht D τ hν h
  refine band_thin_limit M hx hδ hd hbig ht (measurable_bandStrip M δ t w τ) hs htau
    (a := fun n => r (t n) + D * bandWidth n (t n))
    (b := fun n => r (t n) + D * bandWidth n (t n) + τ / (population n * log (1/δ n)))
    ?_ (.of_forall fun _ _ hy => hy.1) (.of_forall fun _ _ hy => hy.2) hE hl hu
  filter_upwards [(occupancy_log hδ hd).eventually_ge_atTop 0] with n hn
  exact le_add_of_nonneg_right (div_nonneg hτ.le
    (mul_nonneg (by unfold population; positivity) hn))

end ParticleReview.Shrinking
