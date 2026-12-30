module

public import ParticleSectionHigherTotal
public import ParticleSectionHigherLimit
public import ParticleSectionHigherProbability
public import ParticleSectionJointRegular

/-! # The same-row projection in every finite positive order

Only the report reads the random index. The projection uses the fixed
horizon, with births through its last completed event and the same
initial cloud. The conclusion also covers fractional absolute powers. -/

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
    {J : ∀ n, DirectNoise X Ω n → ℕ} {r : ℝ}

/-- Integrability on every row and a vanishing absolute moment of the
difference from the projection of the specified mark. -/
def SectionProjectionMoment (π : Measure X) (μ : Measure Ω)
    (D : Kernel X W) (Q : Kernel W X) [IsMarkovKernel D] [IsMarkovKernel Q]
    (z : X → ℝ) (F : ℝ → X → Ω → X) (f : X → ℝ) (H r : ℝ)
    (Y : ∀ n, DirectNoise X Ω n → ℝ) : Prop :=
  let G := sectionBackwardCurve D Q z f H
  let E := fun n (ζ : DirectNoise X Ω n) => |Y n ζ -
    sectionProjection π μ z F (G 0) (sectionCurve G) (NestedSampling.completed n H) ζ| ^ r
  (∀ n, Integrable (E n) (directLaw π μ n)) ∧
    Tendsto (fun n => ∫ ζ, E n ζ ∂directLaw π μ n) atTop (𝓝 0)

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

/-- Equation (6) at any consistent index with a sufficiently small
upper tail beyond a fixed cap. No score is needed. -/
theorem total_projection_Lp (hH : 0 ≤ H) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J)
    (hc : SectionCapped π μ J) (hr : 0 < r) :
    SectionProjectionMoment π μ D Q z F f H r (fun n ζ => sectionReport π z F f (J n ζ) ζ) := by
  have hg := (sectionBackwardCurve_regular D Q S.rank hH hf bf).1
  exact section_difference_moments
    (U := fun n ζ => sectionReport π z F f (J n ζ) ζ)
    (fun n => ((measurable_row_total S.rank S.draw hf (hm n)).sub_const _).const_mul _)
    (S.measurable_projection hg H) (S.total_lp hf bf hm hc) (S.backward_lp hH hf bf)
    (S.total_projection_index hH hf bf hm hJ) hr

/-- Totals use their original mark and ratios use the normalised contrast. -/
theorem coordinate_projection_Lp (hH : 0 ≤ H) (hL : Measurable L)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (h0 : ∀ x, 0 ≤ L x) (hd : 0 < ∫ x, L x ∂π)
    (q : SectionCoordinate X) (hm : ∀ n, Measurable (J n)) (hJ : SectionConsistent π μ H J)
    (hc : SectionCapped π μ J) (hr : 0 < r) :
    SectionProjectionMoment π μ D Q z F (q.effective π L) H r
      (fun n ζ => q.value π z L (J n ζ) (directHistory z F n ζ)) := by
  have hf := q.measurable_effective π hL
  have bf := q.bounded_effective π bL
  have hg := (sectionBackwardCurve_regular D Q S.rank hH hf bf).1
  exact section_difference_moments
    (U := fun n ζ => q.value π z L (J n ζ) (directHistory z F n ζ))
    (fun n => q.measurable_direct π S.rank S.draw hL (hm n)) (S.measurable_projection hg H)
    (S.coordinate_lp hL bL h0 hd q hm hc) (S.backward_lp hH hf bf)
    (S.coordinate_projection_index hH hL bL hd q hm hJ) hr

end SectionRun

/-- Both search conventions use the same deterministic projection. -/
theorem SectionStop.projection_Lp (stop : SectionStop π μ z F L δ H)
    (S : SectionRun π μ ν D Q z F) (h0 : ∀ x, 0 ≤ L x) (q : SectionCoordinate X) (hr : 0 < r) :
    let law := fun I : ∀ n, History X n → ℕ =>
      SectionProjectionMoment π μ D Q z F (q.effective π L) H r
        (fun n ζ => q.value π z L (I n (directHistory z F n ζ)) (directHistory z F n ζ))
    law (History.index z L δ) ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      law (fun n => History.deadline z L δ (b n) n) := by
  have h {I : ∀ n, DirectNoise X Ω n → ℕ} :=
    S.coordinate_projection_Lp (J := I) (r := r) stop.stop.positive.le
      stop.score stop.bounded h0 stop.positive q
  exact ⟨h (measurable_row_index S.rank S.draw stop.score δ) stop.uncapped stop.tail_cap hr,
    fun b hb => h (fun n => measurable_row_deadline S.rank S.draw stop.score δ (b n) n)
      (stop.capped b hb) (stop.tail_cap_deadline b hb) hr⟩

end ParticleReview.Growing
