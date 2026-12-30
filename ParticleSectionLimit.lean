module

public import ParticleSectionGaussian
public import ParticleSectionBackward
public import ParticleSectionCurve
public import ParticleSectionSparseStrip

/-! # Limit laws for the direct exact-section sampler

The response criterion is for a deterministic curve of tests. The two
strict searches need no extra assumptions on the index. The uncompensated
law below without a response hypothesis is for preserved marks.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H C δ : ℝ}

def sectionCurve (G : ℝ → X → ℝ) (n j : ℕ) := G ((j+1:ℝ) / population n)

def SectionResponse (π : Measure X) (μ : Measure Ω) (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (G : ℝ → X → ℝ) (J : ∀ n, DirectNoise X Ω n → ℕ) : Prop :=
  ∀ ε : ℝ, 0 < ε → Tendsto (fun n => (directLaw π μ n).real {ζ |
    ε ≤ |sectionProjection π μ z F f (discounted f) (J n ζ) ζ +
      discountDeviation π D Q z F f (J n ζ) ζ -
      sectionProjection π μ z F (G 0) (sectionCurve G) (J n ζ) ζ|}) atTop (𝓝 0)

theorem SectionRun.curve (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (G : ℝ → X → ℝ) (hg : ∀ t, Measurable (G t)) (bg : ∀ t x, |G t x| ≤ 1)
    (hC : 0 ≤ C) (hg' : ∀ s t : ℝ, ∀ x, |G s x - G t x| ≤ C * |s-t|)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (hr : SectionResponse π μ D Q z F f G J) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance (G 0) π + curveVariance π z H G) :=
  S.response hH hf hb (hg 0) (.of_bound (hg 0).aestronglyMeasurable 1
    (ae_of_all _ (bg 0))) (sectionCurve G) (fun _ _ => hg _) (fun _ _ => bg _)
    (curveVariance_sum S.rank S.uniform hg bg hC hg' hH) J hm hJ hr

def SectionLimits (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (D : Kernel X W) (Q : Kernel W X)
    [IsMarkovKernel D] [IsMarkovKernel Q] (z : X → ℝ) (F : ℝ → X → Ω → X)
    (f : X → ℝ) (H : ℝ) (J : ∀ n, DirectNoise X Ω n → ℕ) : Prop :=
  SectionGaussian π μ (fun n ζ => source π μ z F f (J n ζ) ζ / Real.sqrt (population n))
    (variance f π + sectionVariance π z H f) ∧
  SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ -
    discountDrift μ z F f (J n ζ) ζ) (variance f π + discountVariance π z H f) ∧
  ((∀ a x, z x ≤ a → sectionStep D Q z a f x = f x) →
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance f π + discountVariance π z H f))

theorem SectionRun.limits (S : SectionRun π μ ν D Q z F)
    (hH : 0 ≤ H) (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) : SectionLimits π μ D Q z F f H J :=
  ⟨S.source_index hH hf hb J hm hJ, S.compensated hH hf hb J hm hJ,
    fun hfix => S.preserved hH hf hb hfix J hm hJ⟩

theorem SectionStop.limits (stop : SectionStop π μ z F L δ H) (S : SectionRun π μ ν D Q z F)
    (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    SectionLimits π μ D Q z F f H (fun n ζ => History.index z L δ n (directHistory z F n ζ)) ∧
    ∀ b : ℕ → ℝ, (∃ c > H, ∀ᶠ n in atTop, c ≤ b n) →
      SectionLimits π μ D Q z F f H
        (fun n ζ => History.deadline z L δ (b n) n (directHistory z F n ζ)) :=
  ⟨S.limits stop.stop.positive.le hf hb _ (measurable_row_index S.rank S.draw stop.score δ)
    stop.uncapped, fun b hb' => S.limits stop.stop.positive.le hf hb _
      (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n) (stop.capped b hb')⟩

end ParticleReview.Growing
