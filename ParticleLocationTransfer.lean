module

public import ParticleLocationReports

/-! # Transfer a stopped report by equality of process laws

The two noise spaces can differ on each row. A single measurable
readout of the histories gives identical finite-population laws,
including both moments appearing in the report. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Location
variable {Ω Λ H : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Λ n)] [∀ n, MeasurableSpace (H n)]
    {μ : ∀ n, Measure (Ω n)} {ν : ∀ n, Measure (Λ n)}
    [∀ n, IsProbabilityMeasure (μ n)] [∀ n, IsProbabilityMeasure (ν n)]
    {c V : ℝ}

theorem report_of_identDistrib {X : ∀ n, Ω n → ℝ} {Y : ∀ n, Λ n → ℝ}
    (h : Mix.Report μ X c V) (hm : ∀ n, Measurable (Y n))
    (he : ∀ n, IdentDistrib (X n) (Y n) (μ n) (ν n)) : Mix.Report ν Y c V := by
  obtain ⟨_,hw,hb,hv⟩ := h
  refine ⟨hm,⟨fun n => (measurable_const.mul ((hm n).sub measurable_const)).aemeasurable,
    aemeasurable_id,hw.tendsto.congr ?_⟩,hb.congr ?_,hv.congr ?_⟩
  · intro n
    have hf : Measurable (fun y : ℝ => Real.sqrt (population n) * (y - c)) :=
      measurable_const.mul (measurable_id.sub measurable_const)
    exact Subtype.ext ((he n).comp hf).map_eq
  · intro n
    simp only [(he n).integral_eq]
  · intro n
    simp only [(he n).variance_eq]

theorem report_of_history {P : ∀ n, Ω n → H n} {Q : ∀ n, Λ n → H n}
    (he : ∀ n, IdentDistrib (P n) (Q n) (μ n) (ν n))
    (hq : ∀ n, Measurable (Q n)) {R : ∀ n, H n → ℝ}
    (hr : ∀ n, Measurable (R n)) {X : ∀ n, Ω n → ℝ}
    (hx : ∀ n ζ, X n ζ = R n (P n ζ)) (h : Mix.Report μ X c V) :
    Mix.Report ν (fun n ζ => R n (Q n ζ)) c V := by
  refine report_of_identDistrib h (fun n => (hr n).comp (hq n)) (fun n => ?_)
  rw [show X n = R n ∘ P n from funext (hx n)]
  exact (he n).comp (hr n)

end ParticleReview.Location
