-- Public contracts for the original, unnormalised bounded report.
import ParticleExtensions

noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology ProbabilityTheory
namespace SectionResponseTargets
open ParticleReview.Pool ParticleReview.Growing ParticleReview.Location
attribute [local irreducible] Pool.pickIndex Pool.pick

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z f L u : X → ℝ} {F : ℝ → X → Ω → X} {H K K' δ : ℝ} {B B' : ℝ → X → ℝ}
    (S : SectionRun π μ ν D Q z F)

-- No curve or response assumptions.
include S

theorem existence (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    ∃ K, SectionVolterra D Q z f (sectionIntegrand D Q z f H) H K :=
  sectionIntegrand_spec D Q S.rank hH hf hb

theorem unique (V : SectionVolterra D Q z f B H K) (V' : SectionVolterra D Q z f B' H K') :
    EqOn B B' (Icc 0 H) := V.unique S.rank V'

theorem shell (V : SectionVolterra D Q z f B H K) {s : ℝ} (hs : s ∈ Icc 0 H) :
    HasDerivAt (fun a => ∫ x in {x | z x < a}, sectionPrimitive B H s x ∂π)
      0 (Real.exp (-s)) := V.shell S.rank S.uniform hs

theorem curve (V : SectionVolterra D Q z f B H K) {s : ℝ} (hs : s ∈ Icc 0 H) (x : X) :
    sectionBackwardCurve D Q z f H s x = Real.exp (-s) * f x + ∫ t in s..H, B t x :=
  V.curve_eq S.rank hs x

theorem replace (hH : 0 ≤ H) {C ε : ℝ} (hC : 0 ≤ C) (he : 0 < ε) :
    ReplaceCut π μ D Q z F H C ε := S.replace_cut hH hC ε he

theorem local_error (E : SectionEquation D Q z f B H K) (ε : ℝ) (he : 0 < ε) :
    ∀ᶠ n in atTop, ∀ s ∈ Icc 0 H, (directLaw π μ n).real
      {ζ | ε * Real.sqrt (population n) ≤ |responseError π μ z F f B H s ζ|} ≤
        18 / population n := S.response_tail E ε he

theorem deterministic (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    SectionResponse π μ D Q z F f (sectionBackwardCurve D Q z f H)
      (fun n _ => NestedSampling.completed n H) := S.deterministic_response hH hf hb

-- Equation (6) in probability, with the post-event test and no compensation on the left.
theorem projection (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (ε : ℝ) (he : 0 < ε) :
    let G := sectionBackwardCurve D Q z f H
    Tendsto (fun n => (directLaw π μ n).real {ζ |
      ε ≤ |sectionReport π z F f (NestedSampling.completed n H) ζ -
        sectionProjection π μ z F (G 0) (fun n i => G ((i+1:ℝ)/population n))
          (NestedSampling.completed n H) ζ|}) atTop (𝓝 0) :=
  S.total_projection hH hf hb ε he

theorem nonnegative (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    0 ≤ sectionResponseVariance π D Q z f H := S.response_variance_nonneg hH hf hb

theorem initial (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    SectionGaussian π μ (fun _ ζ => sectionReport π z F f 0 ζ) (variance f π) := by
  simpa only [NestedSampling.completed,mul_zero,Nat.floor_zero,sectionResponseVariance_zero]
    using S.gaussian_deterministic le_rfl hf hb

theorem preserved (hH : 0 ≤ H) (hfix : ∀ a x, z x ≤ a → sectionStep D Q z a f x = f x) :
    sectionResponseVariance π D Q z f H = variance f π + discountVariance π z H f :=
  sectionResponseVariance_preserved π S.rank hH hfix

theorem total (hH : 0 ≤ H) (hf : Measurable f) (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C)
    (J : ∀ n, DirectNoise X Ω n → ℕ) (hm : ∀ n, Measurable (J n))
    (hj : SectionConsistent π μ H J) :
    let G := sectionBackwardCurve D Q z f H
    SectionGaussian π μ (fun n ζ => sectionReport π z F f (J n ζ) ζ)
      (variance (G 0) π + curveVariance π z H G) := S.gaussian_total hH hf hb hm hj

theorem strict_total (stop : SectionStop π μ z F L δ H) (hf : Measurable f)
    (hb : ∃ C : ℝ, ∀ x, |f x| ≤ C) :
    SectionGaussian π μ (fun n ζ => sectionReport π z F f
      (History.index z L δ n (directHistory z F n ζ)) ζ) (sectionResponseVariance π D Q z f H) :=
  (stop.gaussian_total S hf hb).1

theorem posterior (stop : SectionStop π μ z F L δ H) (hu : Measurable u)
    (bu : ∃ C : ℝ, ∀ x, |u x| ≤ C) :
    let V := sectionResponseVariance π D Q z (sectionContrast π L u) H / (∫ x, L x ∂π)^2
    SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
      (History.index z L δ n (directHistory z F n ζ)) ζ) V ∧
    ∀ b : ℕ → ℝ, (∃ t > H, ∀ᶠ n in atTop, t ≤ b n) →
      SectionGaussian π μ (fun n ζ => sectionPosteriorReport π z F L u
        (History.deadline z L δ (b n) n (directHistory z F n ζ)) ζ) V :=
  stop.gaussian_posterior S hu bu

end SectionResponseTargets

#print axioms SectionResponseTargets.existence
#print axioms SectionResponseTargets.unique
#print axioms SectionResponseTargets.shell
#print axioms SectionResponseTargets.curve
#print axioms SectionResponseTargets.replace
#print axioms SectionResponseTargets.local_error
#print axioms SectionResponseTargets.deterministic
#print axioms SectionResponseTargets.projection
#print axioms SectionResponseTargets.nonnegative
#print axioms SectionResponseTargets.initial
#print axioms SectionResponseTargets.preserved
#print axioms SectionResponseTargets.total
#print axioms SectionResponseTargets.strict_total
#print axioms SectionResponseTargets.posterior
