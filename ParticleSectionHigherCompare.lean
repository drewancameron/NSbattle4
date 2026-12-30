module

public import ParticleSectionHigherTracks
public import ParticleSectionMeanSquareCompare

/-! # Expectations of growing statistics through a common strict hit

An event error of order o(N⁻ᵈ) suffices for any history statistic
bounded on every stream by a fixed multiple of Nᵈ. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Shared.Draws
open Pool Location Growing

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X}
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π]
    {z L : X → ℝ} {δ H : ℝ} {d p k : ℕ} {m : ℕ → ℕ} {S : Draws D Q z ρ ν}

attribute [local irreducible] Pool.pickIndex Pool.pick

/-- The statistic is measured under the two implemented laws.
It may use the stopped prefix, including its fresh replacement. -/
theorem TracksOrder.expectation (ht : S.TracksOrder d π m L δ)
    (T : ∀ n, History X n → ℝ) (hm : ∀ n, Measurable (T n))
    (hb : ∃ C : ℝ, 0 ≤ C ∧ ∀ n P, |T n P| ≤ C * population n ^ d)
    (hh : ∀ n (P Q : History X n) i, 1 ≤ i → History.gap z L δ n i P < 0 →
      Slice.Through P Q i → T n P = T n Q)
    {v : ℝ} (he : Tendsto (fun n =>
      ∫ ζ, T n (directHistory z (exactDraw S.d S.G) n ζ) ∂directLaw π (ρ.prod unitDraw) n)
      atTop (𝓝 v)) :
    let Y := fun n ζ => T n (directHistory z (auxiliary (m n) z S.d S.g) n ζ)
    let P := fun n => directLaw π (ρ.prod (blockLaw ν (m n))) n
    (∀ n, Integrable (Y n) (P n)) ∧
      Tendsto (fun n => ∫ ζ, Y n ζ ∂P n) atTop (𝓝 v) := by
  intro Y P
  obtain ⟨C,hC,b⟩ := hb
  obtain ⟨E,hE,h⟩ := ht
  have hy (n) : Measurable (Y n) :=
    (hm n).comp (measurable_directHistory S.rank (measurable_auxiliary (m n) S.rank S.md S.mg) n)
  let X' := fun n ζ => T n (directHistory z (exactDraw S.d S.G) n ζ)
  have hx (n) : Measurable (X' n) :=
    (hm n).comp (measurable_directHistory S.rank (measurable_exactDraw S.md S.mG) n)
  refine ⟨fun n => .of_bound (hy n).aestronglyMeasurable _ (ae_of_all _ fun ζ => b n _),?_⟩
  have hg : Tendsto (fun n => (∫ ζ, X' n ζ ∂directLaw π (ρ.prod unitDraw) n) -
      ∫ ζ, Y n ζ ∂P n) atTop (𝓝 0) := by
    have hlim := hE.const_mul (2*C)
    rw [mul_zero] at hlim
    refine squeeze_zero_norm (fun n => ?_) hlim
    have hn : 0 ≤ population n := by unfold population; positivity
    rw [Real.norm_eq_abs,← mul_assoc,mul_assoc 2 C]
    refine section_integral_gap (hx n) (hy n) (by positivity) (fun _ => b n _) (fun _ => b n _) ?_
    exact fun A hA => h n (T n ⁻¹' A) (hm n hA) (fun P Q i hi hg hPQ =>
      iff_of_eq (congrArg (· ∈ A) (hh n P Q i hi hg hPQ)))
  change Tendsto (fun n => ∫ ζ, X' n ζ ∂directLaw π (ρ.prod unitDraw) n) atTop (𝓝 v) at he
  simpa only [sub_zero,sub_sub_cancel] using he.sub hg

end ParticleReview.Shared.Draws
