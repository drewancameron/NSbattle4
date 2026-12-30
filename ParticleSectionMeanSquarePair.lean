module

public import ParticleSectionMeanSquareLaw
public import ParticleSectionMeanSquareRaw
public import ParticleSectionMeanSquareChain
public import ParticleSectionJointChecks

/-! # Two reports approximated by deterministic completed totals

We use the same probability space for the two approximations. The
variance of their sum identifies the cross term, including for linearly
dependent marks. -/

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
    {f g : X → ℝ} {Y Z : ∀ n, DirectNoise X Ω n → ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem moments_of_total (hH : 0 ≤ H) (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hy : ∀ n, MemLp (Y n) 2 (directLaw π μ n))
    (he : Tendsto (fun n => ∫ ζ, (Y n ζ -
      sectionReport π z F f (NestedSampling.completed n H) ζ)^2 ∂directLaw π μ n) atTop (𝓝 0)) :
    Tendsto (fun n => ∫ ζ, Y n ζ ∂directLaw π μ n) atTop (𝓝 0) ∧
      Tendsto (fun n => variance (Y n) (directLaw π μ n)) atTop
        (𝓝 (sectionResponseVariance π D Q z f H)) := by
  obtain ⟨hi,ht⟩ := S.backward_second hH hf bf
  exact section_square_transfer hi ht hy (section_square_chain hy
    (fun n => S.report_memLp hf bf n (NestedSampling.completed n H)) (fun n => (hi n).1)
    he (S.total_projection_L2 hH hf bf).2)

theorem covariance_of_totals (hH : 0 ≤ H)
    (hf : Measurable f) (bf : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (hg : Measurable g) (bg : ∃ C : ℝ, ∀ x, |g x| ≤ C)
    (hy : ∀ n, MemLp (Y n) 2 (directLaw π μ n))
    (hz : ∀ n, MemLp (Z n) 2 (directLaw π μ n))
    (he : Tendsto (fun n => ∫ ζ, (Y n ζ -
      sectionReport π z F f (NestedSampling.completed n H) ζ)^2 ∂directLaw π μ n) atTop (𝓝 0))
    (hd : Tendsto (fun n => ∫ ζ, (Z n ζ -
      sectionReport π z F g (NestedSampling.completed n H) ζ)^2 ∂directLaw π μ n) atTop (𝓝 0)) :
    Tendsto (fun n => covariance (Y n) (Z n) (directLaw π μ n)) atTop
      (𝓝 (sectionResponseCov π D Q z f g H)) := by
  have hu := (S.moments_of_total hH hf bf hy he).2
  have hv := (S.moments_of_total hH hg bg hz hd).2
  refine section_variance_cross hy hz hu hv ?_
  rw [← sectionResponseVariance_add D Q S.rank S.uniform hH hf bf hg bg]
  have hb : ∃ C : ℝ, ∀ x, |f x + g x| ≤ C := by
    obtain ⟨A,hA⟩ := bf
    obtain ⟨B,hB⟩ := bg
    exact ⟨A+B,fun x => (abs_add_le ..).trans (add_le_add (hA x) (hB x))⟩
  refine (S.moments_of_total hH (hf.add hg) hb
    (Y := fun n ζ => Y n ζ + Z n ζ) (fun n => (hy n).add (hz n)) ?_).2
  have hsum := section_square_sum hy (fun n => S.report_memLp hf bf n (NestedSampling.completed n H))
    hz (fun n => S.report_memLp hg bg n (NestedSampling.completed n H)) he hd
  let u (i : Fin 2) := if i = 0 then f else g
  have hm (i) : Measurable (u i) := by unfold u; split <;> assumption
  have bu (i) : ∃ C : ℝ, ∀ x, |u i x| ≤ C := by unfold u; split <;> assumption
  have hs (n : ℕ) (ζ : DirectNoise X Ω n) := sectionReport_sum π z F hm bu (fun _ => 1)
    (NestedSampling.completed n H) ζ
  simp [Fin.sum_univ_two,u] at hs
  simp_rw [← hs] at hsum
  exact hsum

end SectionRun
end ParticleReview.Growing
