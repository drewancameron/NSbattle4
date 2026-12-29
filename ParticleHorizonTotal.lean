module

public import ParticleHorizonTotalRate
public import ParticleShrinkingPosteriorStop
public import ParticleShrinkingInfiniteStop

/-! # Explicit Lp rates for stopped and infinite signed totals

The same supremum dominates every choice of a finite event index on
the stream and the limiting deletion series. There is no restriction
on the speed of decrease of a positive stopping tolerance. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- The choice of index need only be measurable on the row. -/
theorem indexedTotal_rate (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      ∀ {J : Noise M.toSamplerData n → ℕ}, Measurable J →
      let Y := fun ω => gridTotal S f n ω (J ω) - ∫ x, f x ∂M.prior
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤
        C * population n ^ (-totalExponent M) := by
  obtain ⟨C,hC,hc⟩ := allTotal_rate S hrev p hp B
  refine ⟨C,hC,?_⟩
  intro n f hf bf J hJ Y
  obtain ⟨hm,hl⟩ := hc n hf bf
  have hmY : Measurable Y :=
    ((measurable_from_prod_countable_left
      (f := fun z : Noise M.toSamplerData n × ℕ => gridTotal S f n z.1 z.2)
      (measurable_gridTotal S hf n)).comp (measurable_id.prodMk hJ)).sub_const _
  have hb (ω) : ‖Y ω‖ ≤ allTotalError S f n ω := gridTotal_le_allTotalError S bf n ω (J ω)
  exact ⟨hm.mono' hmY.aestronglyMeasurable (ae_of_all _ hb),(lpNorm_mono_real hm hb).trans hl⟩

/-- Any positive measurable tolerance, including one selected from the
run itself. The mark is fixed before observing that row. -/
theorem stoppedTotal_rate (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {δ : ∀ n, Noise M.toSamplerData n → ℝ}, (∀ n ω, 0 < δ n ω) →
      (∀ n, Measurable (δ n)) → ∀ n : ℕ, ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ B) →
      let Y := fun ω => gridTotal S f n ω (S.stopIndex n ω (δ n ω)) - ∫ x, f x ∂M.prior
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤
        C * population n ^ (-totalExponent M) := by
  obtain ⟨C,hC,hc⟩ := indexedTotal_rate S hrev p hp B
  refine ⟨C,hC,?_⟩
  intro δ hδ hm n f hf bf
  have hj := measurable_toleranceIndex S hδ hm n
  simp only [index,PositivePayoff.likelihood_index] at hj
  exact hc n hf bf hj

/-- Infinite deletion sums are limits along the same streams, so the
all-index rate applies without a second truncation. -/
theorem infiniteTotal_rate (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) (B : ℝ) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n : ℕ, ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ B) →
      let Y := fun ω => infiniteTotal S f n ω - ∫ x, f x ∂M.prior
      MemLp Y p (runLaw M.toSamplerData n) ∧ lpNorm Y p (runLaw M.toSamplerData n) ≤
        C * population n ^ (-totalExponent M) := by
  obtain ⟨C,hC,hc⟩ := allTotal_rate S hrev p hp B
  refine ⟨C,hC,?_⟩
  intro n f hf bf Y
  obtain ⟨hm,hl⟩ := hc n hf bf
  have hmY : Measurable Y := (measurable_infiniteTotal S hf n).sub_const _
  have hb (ω) : ‖Y ω‖ ≤ allTotalError S f n ω :=
    le_of_tendsto' ((gridTotal_tendsto_infiniteTotal S bf n ω).sub_const _).abs
      (gridTotal_le_allTotalError S bf n ω)
  exact ⟨hm.mono' hmY.aestronglyMeasurable (ae_of_all _ hb),(lpNorm_mono_real hm hb).trans hl⟩

end ParticleReview.Shrinking
