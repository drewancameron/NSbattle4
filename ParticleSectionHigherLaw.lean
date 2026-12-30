module

public import ParticleSectionHigherTotal
public import ParticleSectionHigherMixed
public import ParticleSectionJointReports

/-! # All mixed moments at a common consistent index

An upper tail bound beyond one fixed horizon suffices. Consistency
locates the limit, while the cap gives uniform integrability. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Topology
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ}
    {J : ∀ n, DirectNoise X Ω n → ℕ} {p : ℕ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Any finite list of completed totals, with no score assumption. -/
theorem mixed_totals (hH : 0 ≤ H) {v : Fin p → X → ℝ}
    (hv : ∀ i, Measurable (v i)) (bv : ∀ i, ∃ C : ℝ, ∀ x, |v i x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J) (hc : SectionCapped π μ J) :
    SectionMixedMoments π μ (fun n ζ i => sectionReport π z F (v i) (J n ζ) ζ)
      (sectionResponseMatrix π D Q z v H) :=
  (S.joint_total hH hv bv hm hJ).2.mixed_moments
    (fun n i => ((measurable_row_total S.rank S.draw (hv i) (hm n)).sub_const _).const_mul _)
    (fun i => S.total_lp (hv i) (bv i) hm hc)

/-- Any fixed list of totals and posterior averages. Each factor
uses the observed ratio with its zero fallback. -/
theorem mixed_reports (hH : 0 ≤ H) (hL : Measurable L)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π)
    (q : Fin p → SectionCoordinate X) (hm : ∀ n, Measurable (J n))
    (hJ : SectionConsistent π μ H J) (hc : SectionCapped π μ J) :
    SectionMixedMoments π μ
      (fun n ζ i => (q i).value π z L (J n ζ) (directHistory z F n ζ))
      (sectionJointMatrix π D Q z L q H) :=
  (S.joint_reports hH hL bL hd q hm hJ).2.mixed_moments
    (fun n i => (q i).measurable_direct π S.rank S.draw hL (hm n))
    (fun i => S.coordinate_lp hL bL h0 hd (q i) hm hc)

end SectionRun

/-- Both strict searches have the same limiting Gaussian mixed moments.
The deadline may vary with n and has no upper bound. -/
theorem SectionStop.mixed_reports (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (h0 : ∀ x, 0 ≤ L x) (q : Fin p → SectionCoordinate X) :
    let M := sectionJointMatrix π D Q z L q H
    let law := fun I : ∀ n, History X n → ℕ =>
      SectionMixedMoments π μ (fun n ζ i => (q i).value π z L
        (I n (directHistory z F n ζ)) (directHistory z F n ζ)) M
    law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) := by
  have h {I : ∀ n, DirectNoise X Ω n → ℕ} :=
    S.mixed_reports (J := I) stop.stop.positive.le stop.score stop.bounded h0 stop.positive q
  exact ⟨h (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped stop.tail_cap,
    fun b hb => h (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n)
      (stop.capped b hb) (stop.tail_cap_deadline b hb)⟩

end ParticleReview.Growing
