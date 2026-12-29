module

public import ParticleFloorBernstein

/-! # Finite-family estimates used for the lower-bounded walk

The exponent θ can depend on the requested moment order. A common
positive majorant controls the historical counts and the final
positive residual in the source chain. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d}

structure FloorFamilyBounds (S : AdaptiveRule M) (H θ : ℝ) (p : ℕ) where
  K : ℝ
  pos : 0 < K
  theta : θ ∈ Ioc (0:ℝ) 1
  history : ∀ (n : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] (w : ι → Point d → ℝ),
    (∀ i, Measurable (w i)) → (∀ i, 0 ≤ w i) → (∀ i x, w i x ≤ 2) →
    ∀ {a : ℝ}, (∀ i, (∫ x, w i x ∂M.prior) ≤ a) →
    let μ := runLaw M.toSamplerData n
    let N := population n
    ∃ Y : Noise M.toSamplerData n → ℝ, MemLp Y p μ ∧
      lpNorm Y p μ ≤ K * (a^θ + (log (3*(Fintype.card ι : ℝ)) + p)/N) ∧
      (∀ ω i, S.recordMean n ω ⌈N*H⌉₊ (w i) ≤ Y ω) ∧
      (∀ ω i (g : Point d → ℝ), Measurable g → 0 ≤ g → g ≤ w i →
        supError H (S.interpolatedSource n g) ω ≤ sqrt N * Y ω)
  source : ∀ (n : ℕ) {ι : Type} [Fintype ι] [Nonempty ι] (f : ι → Point d → ℝ),
    (∀ i, Measurable (f i)) → (∀ i x, |f i x| ≤ 2) →
    ∀ {σ : ℝ}, (∀ i, lpNorm (f i) 2 M.prior ≤ σ) →
    let μ := runLaw M.toSamplerData n
    let h := log (3*(Fintype.card ι : ℝ)) + p
    MemLp (S.sourceTestMaximum n H f) p μ ∧
      lpNorm (S.sourceTestMaximum n H f) p μ ≤
        K * (σ^θ * sqrt h + h / sqrt (population n))

end ParticleReview.AdaptiveRule
