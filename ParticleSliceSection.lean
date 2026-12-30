module

public import ParticleSliceFlag
public import ParticleSliceWarp
public import ParticleSliceQuantile

/-! # Redrawing a strict section under its own rank distribution

The local mass floor can differ from the marginal floor. A conditional
rank distribution may have gaps, including at the seed's rank. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice

variable {X : Type} [MeasurableSpace X] [MeasurableSingletonClass X]
    {π : Measure X} [IsProbabilityMeasure π] {z : X → ℝ} {G : ℝ → X → ℝ → X}

theorem represent_section [NullSingletonClass (π.map z)] (hz : Measurable z)
    (hp : ∀ b : ℝ, 0 < b → 0 < cdf π z b)
    (hd : ∀ a x, unitDraw.map (G a x) = Slice.exact π z a x) : Representable π z G := by
  intro b hb
  have hq := continuous_cdf π hz
  have hm := hq.measurable.comp hz
  have hu := cdf_uniform π hz
  obtain ⟨l,hl,hcl,hr⟩ := clean_cover π hm hu (hp b hb)
  refine ⟨l.map (fun s => s.warp hq),by simpa using hl,fun a ha _ x hx f B hf hB => ?_⟩
  rw [hcl.warp hz hq (cdf_cut π hz a) hf hB,hd,← exact_cdf π hz a x]
  have h1 := cdf_le_one π z a
  exact Resets.value (hr _ (cdf_mono π z ha) h1) hm hu (hp a (hb.trans_le ha))
    h1 hf hB (cdf_mono π z hx)

end ParticleReview.Slice
