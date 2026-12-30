module

public import ParticleSectionMeanSquarePair
public import ParticleSectionMeanSquareRandom
public import ParticleSectionMeanSquareRatio

/-! # Scaled bias and covariance of actual reports

The index must have error probability o(1/N) at each fixed accuracy.
This condition holds at deterministic horizons and at both strict searches.
The two reports may be totals, ratios, or one of each. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Set Filter Topology
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z L : X → ℝ} {F : ℝ → X → Ω → X} {H δ : ℝ} {p : ℕ}
    {J : ∀ n, DirectNoise X Ω n → ℕ}

/-- The reports are unscaled. Taking the same report twice gives the
variance limit. Interchanging the coordinates gives the second bias. -/
def SectionMoments {A : ℕ → Type} [∀ n, MeasurableSpace (A n)] (P : ∀ n, Measure (A n))
    (T U : ∀ n, A n → ℝ) (t C : ℝ) : Prop :=
  Tendsto (fun n => Real.sqrt (population n) * ((∫ x, T n x ∂P n) - t)) atTop (𝓝 0) ∧
  Tendsto (fun n => population n * covariance (T n) (U n) (P n)) atTop (𝓝 C)

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem coordinate_L2 (hH : 0 ≤ H) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    (q : SectionCoordinate X) (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    Tendsto (fun n => ∫ ζ, (q.value π z L (J n ζ) (directHistory z F n ζ) -
      sectionReport π z F (q.effective π L) (NestedSampling.completed n H) ζ)^2
        ∂directLaw π μ n) atTop (𝓝 0) := by
  have hf := q.measurable_effective π hL
  have bf := q.bounded_effective π bL
  have hi := S.report_at_memLp hf bf hm
  have hw := S.window_L2 hH hf bf hm hJ
  refine section_square_chain (fun n => q.value_memLp S hL h0 (hm n)) hi
    (fun n => S.report_memLp hf bf n (NestedSampling.completed n H))
    (S.effective_L2 hL h0 bL hp q hm hJ ?_) hw
  obtain ⟨hmean,hvar⟩ := S.moments_of_total hH hf bf hi hw
  let v := sectionResponseVariance π D Q z (q.effective π L) H
  have hv : 0 ≤ v := S.response_variance_nonneg hH hf bf
  have h := hvar.add (hmean.pow 2)
  rw [zero_pow (by decide : (2:ℕ) ≠ 0),add_zero] at h
  refine ⟨v+1,by positivity,?_⟩
  filter_upwards [h.eventually_lt_const (lt_add_one v)] with n hn
  rw [variance_eq_sub (hi n),sub_add_cancel] at hn
  exact hn.le

theorem joint_moments (hH : 0 ≤ H) (hL : Measurable L) (h0 : ∀ x, 0 ≤ L x)
    (bL : ∃ C : ℝ, ∀ x, |L x| ≤ C) (hp : 0 < ∫ x, L x ∂π)
    (q r : SectionCoordinate X) (hm : ∀ n, Measurable (J n)) (hJ : SectionFast π μ H J) :
    SectionMoments (directLaw π μ)
      (fun n ζ => q.statistic z L (J n ζ) (directHistory z F n ζ))
      (fun n ζ => r.statistic z L (J n ζ) (directHistory z F n ζ))
      (q.centre π L) (sectionResponseCov π D Q z (q.effective π L) (r.effective π L) H) := by
  have hq := S.coordinate_L2 hH hL h0 bL hp q hm hJ
  have hr := S.coordinate_L2 hH hL h0 bL hp r hm hJ
  have hmean := (S.moments_of_total hH (q.measurable_effective π hL) (q.bounded_effective π bL)
    (fun n => q.value_memLp S hL h0 (hm n)) hq).1
  have hcov := S.covariance_of_totals hH (q.measurable_effective π hL) (q.bounded_effective π bL)
    (r.measurable_effective π hL) (r.bounded_effective π bL)
    (fun n => q.value_memLp S hL h0 (hm n)) (fun n => r.value_memLp S hL h0 (hm n)) hq hr
  simp_rw [SectionCoordinate.value_eq] at hmean hcov
  exact section_raw_moments (fun n => q.statistic_memLp S hL h0 (hm n))
    (fun n => r.statistic_memLp S hL h0 (hm n)) hmean hcov

end SectionRun
end ParticleReview.Growing
