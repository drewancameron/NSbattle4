module

public import ParticleSectionContinuous
public import ParticleSectionLLN
public import ParticleSectionSquare
public import ParticleSectionPool

/-! # One strict crossing for the exact shared-section sampler

The crossing and all deadline estimates precede the choice of bounded
report. At fixed accuracy, exact report errors have superpolynomially
small probability. The growing pool gives o(1) or o(1/N) according to
the growth hypothesis. See ParticleSectionResponseReports for the
exact marginal central limit theorems. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview
open Pool Location

namespace Growing
variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {ν : Measure W} [IsProbabilityMeasure ν]
    {μ : Measure Ω} [IsProbabilityMeasure μ]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L u : X → ℝ} {F : ℝ → X → Ω → X} {t ε δ a : ℝ}

structure SectionStop (π : Measure X) [IsProbabilityMeasure π] (μ : Measure Ω)
    [IsProbabilityMeasure μ] (z : X → ℝ) (F : ℝ → X → Ω → X) (L : X → ℝ) (δ t : ℝ) : Prop where
  score : Measurable L
  bounded : ∃ B : ℝ, ∀ x, |L x| ≤ B
  positive : 0 < ∫ x, L x ∂π
  stop : Pool.DirectStop π μ z F L δ t
  miss : ∀ {H : ℝ}, t < H → Slice.Small π μ z F (Slice.missed z L δ H)
  index : ∀ {ε : ℝ}, 0 < ε → Slice.Small π μ z F
    (fun n => {P | ε ≤ |(History.index z L δ n P : ℝ) / population n - t|})
  totals : SectionTotals π μ z F

theorem SectionRun.stopped [StandardBorelSpace X] (S : SectionRun π μ ν D Q z F)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) (hδ : 0 < δ) :
    ∃ t, SectionStop π μ z F L δ t := by
  obtain ⟨hp,t,stop,miss,idx⟩ := section_stop S.rank S.uniform hL h0 hb ha ha1 hs S.draw hδ
    (fun hH hε => S.gap hL hb hδ hH hε)
  exact ⟨t,hL,hb,hp,stop,miss,idx,S.totals⟩

theorem SectionStop.reports (h : SectionStop π μ z F L δ t)
    (hu : Measurable u) (bu : ∃ U : ℝ, ∀ x, |u x| ≤ U) (hε : 0 < ε) :
    let R := fun J : ∀ n, History X n → ℕ =>
      Slice.Small π μ z F (fun n => {P |
        ε ≤ |History.total z u n (J n P) P - ∫ x, u x ∂π| ∨
        ε ≤ |History.posterior z L u n (J n P) P -
          (∫ x, L x * u x ∂π) / (∫ x, L x ∂π)|})
    R (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
      R (fun n => History.deadline z L δ (b n) n) :=
  SectionTotals.reports h.totals h.score h.bounded h.positive h.stop.positive h.miss hu bu hε

end Growing

namespace Shared
open Growing
attribute [local irreducible] Pool.pickIndex Pool.pick

variable {X W U V : Type} [MeasurableSpace X] [MeasurableSpace W]
    [MeasurableSpace U] [MeasurableSpace V]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {ρ : Measure U} [IsProbabilityMeasure ρ] {ν : Measure V} [IsProbabilityMeasure ν]
    {π : Measure X} [IsProbabilityMeasure π] {η : Measure W} [IsProbabilityMeasure η]
    {z L : X → ℝ} [∀ w, NullSingletonClass ((Q w).map z)]
    {δ a : ℝ} {moments : Bool} {m : ℕ → ℕ}

/-- Exact and finite laws at one crossing. No minorisation or averaged
mass bound is imposed on a positive score band. -/
theorem Draws.section_laws [StandardBorelSpace X] (S : Draws D Q z ρ ν)
    (h : (π ⊗ₘ D).map Prod.swap = η ⊗ₘ Q) (hu : π.map z = unitDraw)
    (hm : ∀ A : ℝ, ∀ᶠ n in atTop, population n ^ (moments.toNat+1) *
      Real.exp (A * slowRoot n) ≤ (m n : ℝ) + 1)
    (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x) (hb : ∃ B : ℝ, ∀ x, |L x| ≤ B)
    (ha : 0 < a) (ha1 : a ≤ 1) (hs : ∀ᵐ x ∂π, 0 < L x ↔ z x < a) (hδ : 0 < δ) :
    ∃ t, SectionStop π (ρ.prod unitDraw) z (exactDraw S.d S.G) L δ t ∧
      RowStop π (fun n => ρ.prod (blockLaw ν (m n))) z
        (fun n => auxiliary (m n) z S.d S.g) L δ t ∧ S.Tracks moments π m L δ := by
  obtain ⟨t,stop⟩ := (S.sectionRun h hu).stopped hL h0 hb ha ha1 hs hδ
  exact ⟨t,stop,S.transfer_stop h hm hL stop.stop stop.miss⟩

namespace Square
open Pool.Square (rank map_rank)

theorem run : SectionRun prior (unitDraw.prod unitDraw) Square.ν Square.D Square.Q rank
    (exactDraw draw implementation.G) :=
  implementation.sectionRun joint map_rank

theorem stopped_sections (hδ : 0 < δ) :
    SectionStop prior (unitDraw.prod unitDraw) rank (exactDraw draw implementation.G)
      halfScore δ (plateauTime δ) := by
  obtain ⟨t,h⟩ := run.stopped measurable_halfScore halfScore_nonneg ⟨1,abs_halfScore⟩
    (a := 1/2) (by norm_num) (by norm_num) (ae_of_all _ halfScore_positive) hδ
  rwa [h.stop.unique (plateauTime_pos hδ).le (plateau_crossing hδ)]

theorem pool_stop (moments : Bool) (hδ : 0 < δ) :
    RowStop prior (fun n => unitDraw.prod (blockLaw prior (subpowerPool moments n))) rank
      (fun n => pool (subpowerPool moments n)) halfScore δ (plateauTime δ) := by
  have h := stopped_sections hδ
  exact (implementation.transfer_stop joint (subpower_lower moments) measurable_halfScore
    h.stop h.miss).1

theorem quarter_reports (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    Slice.Small prior (unitDraw.prod unitDraw) rank (exactDraw draw implementation.G)
      (fun n => {P | let j := History.index rank halfScore δ n P
        ε ≤ |History.total rank quarterMark n j P - 1/4| ∨
        ε ≤ |History.posterior rank halfScore quarterMark n j P - 1/2|}) := by
  have h := ((stopped_sections hδ).reports measurable_quarterMark ⟨1,abs_quarterMark⟩ hε).1
  rwa [quarterMark_integral,quarter_posterior] at h

theorem quarter_pool (moments : Bool) (hδ : 0 < δ) {ε : ℝ} (hε : 0 < ε) :
    implementation.PoolSmall moments prior (subpowerPool moments)
      (fun n => {P | let j := History.index rank halfScore δ n P
        ε ≤ |History.total rank quarterMark n j P - 1/4| ∨
        ε ≤ |History.posterior rank halfScore quarterMark n j P - 1/2|}) := by
  have h := stopped_sections hδ
  have ht := (implementation.transfer_stop joint (subpower_lower moments)
    measurable_halfScore h.stop h.miss).2
  have he := (ht.reports h.totals h.score h.bounded h.positive h.stop.positive h.miss
    measurable_quarterMark ⟨1,abs_quarterMark⟩ hε).1
  rwa [quarterMark_integral,quarter_posterior] at he

end Square
end Shared
end ParticleReview
