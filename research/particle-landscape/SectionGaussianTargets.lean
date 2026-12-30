-- Public contracts for the exact-section source, drift and response reduction.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
namespace SectionGaussianTargets
open ParticleReview.Pool ParticleReview.Growing ParticleReview.Location

attribute [local irreducible] Pool.pickIndex Pool.pick
variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z g f L : X → ℝ} {F : ℝ → X → Ω → X} {H C V δ s t a b : ℝ} {n j : ℕ}
    (S : SectionRun π μ ν D Q z F)

include S

-- The historical sum of squares pays for all prefixes, including zero.
theorem family {ι : Type} [Fintype ι] [Nonempty ι] (u : ι → X → ℝ)
    (hu : ∀ i, Measurable (u i)) (bu : ∀ i x, |u i x| ≤ 1)
    (hs : 0 ≤ s) (hi : ∀ i, (∫ x, u i x ^ 2 ∂π) ≤ s^2) (ht : 0 < t) (n k : ℕ) :
    let α := Real.log (Fintype.card ι) + t
    let B := (1+4/(n+1:ℝ))^k * (2 * population n * s + α)
    (directLaw π μ n).real {ζ | ∃ j ≤ k, ∃ i,
      2 * Real.sqrt (B*α) + 4*α ≤ |source π μ z F (u i) j ζ|} ≤ 3 * Real.exp (-t) := by
  have he : 4 / (n+1:ℝ) = 2 / (n+1:ℝ) * 2 := by ring
  rw [he]
  exact source_family_bound μ S.joint S.rank S.draw S.bound n k u hu bu hs hi ht le_rfl

theorem depth (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ n : ℕ, ∀ v : ℝ, 0 ≤ v →
      (directLaw π μ n).real {ζ | ¬ Quiet π μ D Q z F f n (NestedSampling.completed n H)
        (C * (1+v) * Real.sqrt (population n)) ζ} ≤ 12 * Real.exp (-v) := S.quiet_root hH

theorem root (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
    ∀ n : ℕ, ∀ v : ℝ, 0 ≤ v →
    let M := C * (1+v) * Real.sqrt (population n)
    (directLaw π μ n).real {ζ | ¬ (RootGood π z F f n H M ζ ∧
      ∀ j ≤ NestedSampling.completed n H,
        |directPrediction μ z F f (Slice.past z F j ζ).2 - inflow π z n j f| ≤
          5 * driftFactor H * M / population n)} ≤ 14 * Real.exp (-v) := S.root hH

theorem small_word {d : ℕ} (hg : Measurable g) (hf : Measurable f) (h0 : 0 ≤ f)
    (h1 : ∀ x, f x ≤ 1) (hd : ∀ x, |g x| ≤ f x) (hs : (∫ x, f x ∂π) ≤ s)
    (w : Fin d → ℝ) : (∫ x, realWord D Q z g w x ^ 2 ∂π) ≤ s :=
  realWord_sq_of_envelope S.joint S.rank hg hf h0 h1 hd hs w

theorem envelope (h : a ≤ b) : (∫ x, stripEnvelope D Q z a b x ∂π) ≤ 2 * (b-a) :=
  stripEnvelope_integral S.joint S.rank S.uniform h

theorem overlap (hf : Integrable f π) (h0 : 0 ≤ f) (hH : 0 ≤ H) (ha : 0 ≤ a) (n : ℕ) :
    (∑ i ∈ Finset.range (NestedSampling.completed n H),
      ∫ x in {x | |z x - radius n i| ≤ a}, f x ∂π) ≤
      (2 + 2 * population n * Real.exp H * a) * (∫ x, f x ∂π) :=
  radius_strip_overlap S.rank hf h0 hH ha n

-- The deterministic family may change with the row. All marks and prefixes
-- share the same exceptional event, with no section mass floor.
theorem small_tests (hH : 0 ≤ H) {ι : ℕ → Type} [∀ n, Fintype (ι n)] [∀ n, Nonempty (ι n)]
    (g : ∀ n, ι n → X → ℝ) (hg : ∀ n i, Measurable (g n i))
    (hb : ∀ n i x, |g n i x| ≤ 1) {M A : ℝ} (hM : 0 ≤ M) (hA : 0 ≤ A)
    (hc : ∀ᶠ n in atTop, Real.log (Fintype.card (ι n)) ≤ A * Real.log (population n))
    (hm : ∀ᶠ n in atTop, ∀ i, (∫ x, |g n i x| ∂π) ≤
      M * Real.log (population n) / Real.sqrt (population n))
    (ε : ℝ) (hε : 0 < ε) (p : ℕ) :
    Tendsto (fun n => population n ^ p * (directLaw π μ n).real
      {ζ | ∃ j ≤ NestedSampling.completed n H, ∃ i,
        ε * Real.sqrt (population n) ≤
          |recordSum z (g n i) (Slice.past z F j ζ) - fluid π z n j (g n i)|})
      atTop (𝓝 0) := S.small_tests hH g hg hb hM hA hc hm ε hε p

theorem flat (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) (ha : a ∈ Icc (0:ℝ) 1)
    (hj : j / population n ≤ H) :
    |fluid π z n j (maskedStep D Q z a f) -
      population n / radius n j * (∫ x in {x | z x < a}, f x ∂π)| ≤
      population n * Real.exp (2 * H) * |a - radius n j| ^ 2 :=
  fluid_maskedStep_flat S.joint S.rank S.uniform hf hb ha hj

theorem bracket (u : ℕ → ℕ → X → ℝ) (hu : ∀ n j, Measurable (u n j))
    (bu : ∀ n j x, |u n j x| ≤ 1) (hH : 0 ≤ H) :
    Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      ∫ ζ, |(directPrediction μ z F (fun x => u n j x ^ 2) (Slice.past z F j ζ).2 -
        (directPrediction μ z F (u n j) (Slice.past z F j ζ).2)^2) - sectionVar π z n j (u n j)|
        ∂directLaw π μ n) / population n) atTop (𝓝 0) := S.bracket_array u hu bu hH

theorem array (hH : 0 ≤ H) (hg : Measurable g) (bg : MemLp g 2 π)
    (u : ℕ → ℕ → X → ℝ) (hu : ∀ n j, Measurable (u n j)) (bu : ∀ n j x, |u n j x| ≤ 1)
    (hs : Tendsto (fun n => (∑ j ∈ Finset.range (NestedSampling.completed n H),
      sectionVar π z n j (u n j)) / population n) atTop (𝓝 V)) :
    TendstoInDistribution (Ω := DirectNoise X Ω) (m := fun _ => Prod.instMeasurableSpace)
      (fun n ζ => sectionInitial π g n ζ + sectionNoise μ z F u H n ζ) atTop id
      (directLaw π μ) (gaussianReal 0 (variance g π + V).toNNReal) :=
  S.driving hH hg bg u hu bu hs

theorem moving (hH : 0 ≤ H) (G : ℝ → X → ℝ) (hg : ∀ t, Measurable (G t))
    (bg : ∀ t x, |G t x| ≤ 1) (hC : 0 ≤ C)
    (hc : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) :
    SectionGaussian π μ (fun n ζ => sectionProjection π μ z F (G 0)
      (sectionCurve G) (J n ζ) ζ) (variance (G 0) π + curveVariance π z H G) :=
  S.driving_index hH (hg 0) (.of_bound (hg 0).aestronglyMeasurable 1 (ae_of_all _ (bg 0)))
    (sectionCurve G) (fun _ _ => hg _) (fun _ _ => bg _)
    (curveVariance_sum S.rank S.uniform hg bg hC hc hH) J hm hJ

omit S [IsProbabilityMeasure π] [IsProbabilityMeasure μ] in
theorem widths (hb : ∀ x, |f x| ≤ 1) (j : ℕ) (ζ : DirectNoise X Ω n) :
    |sectionReport π z F f j ζ - (sectionProjection π μ z F f (discounted f) j ζ +
      discountDrift μ z F f j ζ)| ≤ 2 / Real.sqrt (population n) :=
  total_discount π μ z F f j ζ hb

theorem mean (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 < C ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n j : ℕ, j ≤ NestedSampling.completed n H →
        (∫ ζ, |Real.sqrt (population n) *
          (directPrediction μ z F f (Slice.past z F j ζ).2 -
            History.liveMean f n j (directHistory z F n ζ))| ∂directLaw π μ n) ≤ C :=
  S.live_bound hH

section Index
variable (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J)
include hH hf hb hJ

theorem cancellation (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |discountDrift μ z F f (J n ζ) ζ - discountDeviation π D Q z F f (J n ζ) ζ|})
      atTop (𝓝 0) := S.discount_residual_consistent hf hb hH J hJ ε hε

theorem window (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (J n ζ) ζ -
        sectionReport π z F f (NestedSampling.completed n H) ζ|}) atTop (𝓝 0) :=
  S.total_window hH hf hb hJ ε hε

include hm

theorem noise :
    SectionGaussian π μ (fun n ζ => source π μ z F f (J n ζ) ζ / Real.sqrt (population n))
      (variance f π + sectionVariance π z H f) := S.source_index hH hf hb J hm hJ

theorem compensated :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ -
      discountDrift μ z F f (J n ζ) ζ) (variance f π + discountVariance π z H f) :=
  S.compensated hH hf hb J hm hJ

theorem preserved (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance f π + discountVariance π z H f) := S.preserved hH hf hb hfix J hm hJ

-- The outstanding hypothesis refers only to a deterministic horizon.
theorem corrected (G : ℝ → X → ℝ) (hg : ∀ t, Measurable (G t)) (bg : ∀ t x, |G t x| ≤ 1)
    (hC : 0 ≤ C) (hc : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|)
    (hr : SectionResponse π μ D Q z F f G (fun n _ => NestedSampling.completed n H)) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance (G 0) π + curveVariance π z H G) := S.reduce hH hf hb G hg bg hC hc hr hm hJ
end Index

theorem stop (st : SectionStop π μ z F L δ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    SectionLimits π μ D Q z F f H (fun n ζ => History.index z L δ n (directHistory z F n ζ)) ∧
    ∀ b : ℕ → ℝ, (∃ c > H, ∀ᶠ n in atTop, c ≤ b n) →
      SectionLimits π μ D Q z F f H
        (fun n ζ => History.deadline z L δ (b n) n (directHistory z F n ζ)) :=
  st.limits S hf hb

theorem posterior {u : X → ℝ}
    (hL : Measurable L) (bL : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (hp : 0 < ∫ x, L x ∂π)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J)
    (hc : SectionGaussian π μ
      (fun n ζ => sectionReport π z F (sectionContrast π L u) (J n ζ) ζ) V) :
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u (J n ζ) ζ)
      (V / (∫ x, L x ∂π)^2) := S.posterior_index hL bL hu bu hp hm hJ hc

theorem stopped_ratio {u : X → ℝ} (st : SectionStop π μ z F L δ H)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (ha : 0 < a)
    (hb : ∀ x, |sectionContrast π L u x| ≤ a)
    (hd : SectionGaussian π μ (fun n ζ => sectionReport π z F
      (fun x => sectionContrast π L u x / a) (NestedSampling.completed n H) ζ) V) :
    let v := a^2 * V / (∫ x, L x ∂π)^2
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
      (History.index z L δ n (directHistory z F n ζ)) ζ) v ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) v :=
  st.posterior_limits S hu bu ha hb hd

end SectionGaussianTargets
