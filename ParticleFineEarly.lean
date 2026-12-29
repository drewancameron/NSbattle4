module

public import ParticleFineEarlyCopy
public import ParticleFineEarlyPair

/-! # Early visits clear a strict cut below the population mesh

An inside label at a fraction u of the excess time, with 0 < u < 1,
has enough time to gain another label and then fill the cloud. The
failure probability vanishes even for an arbitrary sequence of cuts. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Filter Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- The early-clearance conclusion permits an arbitrary row-dependent rank. -/
theorem fine_early_clear_all (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0)) (a : ℕ → ℝ)
    {u : ℝ} (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      0 < strictCount M (a n) n ω (completed n (u * occupancyScale n (δ n))) ∧
      a n ≤ currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) := by
  have hR := occupancyScale_tendsto hδ hr
  let T (n : ℕ) := (1+u)/2 * occupancyScale n (δ n)
  have hT : Tendsto (fun n => T n - u * occupancyScale n (δ n)) atTop atTop := by
    simp only [T,← sub_mul]
    exact hR.const_mul_atTop (by linarith only [hu'])
  have h := (fine_second_visit M a (hR.const_mul_atTop hu) hT).add
    (fine_early_pair M hδ hr a hu hu')
  rw [add_zero] at h
  refine squeeze_zero (fun _ => measureReal_nonneg) (fun n =>
    (measureReal_mono ?_).trans (measureReal_union_le ..)) h
  rintro ω ⟨hi,hq⟩
  rcases lt_or_ge (strictCount M (a n) n ω (completed n (T n))) 2 with h|h
  · exact Or.inl ⟨hi,h⟩
  exact Or.inr ⟨h,hq⟩

/-- Applied to the strict rank cut of mass a/(N R), early presence
followed by incomplete clearance at the first strict hit has vanishing
probability. -/
theorem fine_early_clear (hδ : ∀ n, 0 < δ n)
    (hr : Tendsto (fun n => population n * δ n) atTop (𝓝 0))
    {a u : ℝ} (_ha : 0 < a) (hu : 0 < u) (hu' : u < 1) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      0 < strictCount M (a / (population n * occupancyScale n (δ n))) n ω
        ⌊population n * (u * occupancyScale n (δ n))⌋₊ ∧
      a / (population n * occupancyScale n (δ n)) ≤
        currentMass M n ω (stopIndex M.toSamplerData n ω (δ n))}) atTop (𝓝 0) :=
  fine_early_clear_all M hδ hr (fun n => a / (population n * occupancyScale n (δ n))) hu hu'

end ParticleReview.Shrinking
