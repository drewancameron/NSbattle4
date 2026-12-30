module

public import ParticleSliceRare
public import ParticleMixRare

/-! # Stopped direct samplers with row-dependent event spaces

Each row uses one fixed event law and update. Both can change with the population.
The two report contracts use the same Gaussian scales for the uncapped search and
all finite deadlines eventually beyond the crossing by a fixed margin. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
namespace ParticleReview.Growing
open Pool Location Menu

variable {E : Type*} [MeasurableSpace E] {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]

structure RowStop (π : Measure E) [IsProbabilityMeasure π] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (z : E → ℝ) (F : ∀ n, ℝ → E → Ω n → E)
    (L : E → ℝ) (δ t : ℝ) : Prop where
  positive : 0 < t
  crossing : gapCentre π z L δ t = 0
  before : ∀ s, 0 ≤ s → s < t → 0 < gapCentre π z L δ s
  after : ∀ s, t < s → gapCentre π z L δ s < 0
  measurable : ∀ n, Measurable (directIndex z (F n) L δ n)
  miss : Tendsto (fun n => directLaw π (μ n) n {ζ | directIndex z (F n) L δ n ζ = 0})
    atTop (𝓝 0)
  consistent : ∀ ε : ℝ, 0 < ε → Tendsto (fun n => directLaw π (μ n) n
    {ζ | ε ≤ |(directIndex z (F n) L δ n ζ : ℝ) / population n - t|}) atTop (𝓝 0)

section Fixed
variable {Λ : Type*} [MeasurableSpace Λ] {π : Measure E} [IsProbabilityMeasure π]
    {ν : Measure Λ} [IsProbabilityMeasure ν] {z L : E → ℝ} {G : ℝ → E → Λ → E} {δ t : ℝ}

theorem ofDirectStop (h : DirectStop π ν z G L δ t) :
    RowStop π (fun _ => ν) z (fun _ => G) L δ t :=
  ⟨h.positive,h.crossing,h.before,h.after,h.measurable,h.miss,h.consistent⟩

theorem RowStop.direct (h : RowStop π (fun _ => ν) z (fun _ => G) L δ t) :
    DirectStop π ν z G L δ t :=
  ⟨h.positive,h.crossing,h.before,h.after,h.measurable,h.miss,h.consistent⟩
end Fixed

def WeakReport (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : ∀ n, Ω n → ℝ) (c V : ℝ) : Prop :=
  (∀ n, Measurable (Y n)) ∧
  TendstoInDistribution (fun n ζ => Real.sqrt (population n) * (Y n ζ - c)) atTop id μ
    (gaussianReal 0 V.toNNReal)

def Report (moments : Bool) (μ : ∀ n, Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (Y : ∀ n, Ω n → ℝ) (c V : ℝ) : Prop :=
  if moments then Mix.Report μ Y c V else WeakReport μ Y c V

def Reports (moments : Bool) (π : Measure E) [IsProbabilityMeasure π] (μ : ∀ n, Measure (Ω n))
    [∀ n, IsProbabilityMeasure (μ n)] (z : E → ℝ) (F : ∀ n, ℝ → E → Ω n → E)
    (L u : E → ℝ) (δ t α β V W : ℝ) : Prop :=
  let P := fun n => directHistory z (F n) n
  let R := fun J : ∀ n, History E n → ℕ =>
    Report moments (fun n => directLaw π (μ n) n)
      (fun n ζ => History.total z u n (J n (P n ζ)) (P n ζ)) α V ∧
    Report moments (fun n => directLaw π (μ n) n)
      (fun n ζ => History.posterior z L u n (J n (P n ζ)) (P n ζ)) β W
  R (History.index z L δ) ∧
  ∀ b : ℕ → ℝ, (∃ c > t, ∀ᶠ n in atTop, c ≤ b n) →
    R (fun n => History.deadline z L δ (b n) n)

abbrev RowReports := Reports (E := E) (Ω := Ω) true
abbrev WeakReports := Reports (E := E) (Ω := Ω) false

variable {π : Measure E} [IsProbabilityMeasure π] {μ : ∀ n, Measure (Ω n)}
    [∀ n, IsProbabilityMeasure (μ n)] {z L u : E → ℝ} {F G : ∀ n, ℝ → E → Ω n → E}
    {δ t α β V W : ℝ}

theorem RowReports.weak (h : RowReports π μ z F L u δ t α β V W) :
    WeakReports π μ z F L u δ t α β V W :=
  ⟨⟨⟨h.1.1.1,h.1.1.2.1⟩,⟨h.1.2.1,h.1.2.2.1⟩⟩, fun b hb =>
    ⟨⟨(h.2 b hb).1.1,(h.2 b hb).1.2.1⟩,⟨(h.2 b hb).2.1,(h.2 b hb).2.2.1⟩⟩⟩

theorem RowStop.unique (h : RowStop π μ z F L δ t)
    {s : ℝ} (hs : 0 ≤ s) (he : gapCentre π z L δ s = 0) : s = t := by
  rcases lt_trichotomy s t with hlt | heq | hgt
  · exact ((h.before s hs hlt).ne' he).elim
  · exact heq
  · exact ((h.after s hgt).ne he).elim

end ParticleReview.Growing
