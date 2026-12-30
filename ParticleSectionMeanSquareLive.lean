module

public import ParticleSectionResponse
import HistoricalHigherMoments
import SimplexL2

/-! # Uniform moments for the scaled prediction minus the live mean

A shift of log 42 in the confidence parameter absorbs the prefactor
in the live tail. The resulting affine exponential bound controls each
integer moment before the deterministic mark and event are chosen.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open Real (exp sqrt log)
namespace ParticleReview.Growing
open Pool Location

variable {X W Ω : Type} [MeasurableSpace X] [MeasurableSpace W] [MeasurableSpace Ω]
    {π : Measure X} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure W} [IsProbabilityMeasure ν]
    {D : Kernel X W} {Q : Kernel W X} [IsMarkovKernel D] [IsMarkovKernel Q]
    {z : X → ℝ} {F : ℝ → X → Ω → X} {H : ℝ}

namespace SectionRun
variable (S : SectionRun π μ ν D Q z F)
include S

theorem live_lp (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n j : ℕ, j ≤ NestedSampling.completed n H →
        let Y := fun ζ : DirectNoise X Ω n => sqrt (population n) *
          (directPrediction μ z F f (Slice.past z F j ζ).2 -
            History.liveMean f n j (directHistory z F n ζ))
        MemLp Y p (directLaw π μ n) ∧ lpNorm Y p (directLaw π μ n) ≤ A := by
  obtain ⟨C,hC,hT⟩ := S.live_tail hH
  have hl : 0 ≤ log 42 := Real.log_nonneg (by norm_num)
  refine ⟨C * (1 + log 42) + C * p, by positivity, fun {f} hf hb n j hj => ?_⟩
  intro Y
  have hm : Measurable Y := S.live_measurable hf hb n j
  have ht (u : ℝ) (hu : 0 < u) : (directLaw π μ n).real
      {ζ | C * (1 + log 42) + C * u < |Y ζ|} ≤ exp (-u) := by
    rw [← mul_add,add_assoc]
    refine (hT hf hb n j hj (log 42 + u) (add_nonneg hl hu.le)).trans_eq ?_
    rw [neg_add,Real.exp_add,Real.exp_neg,Real.exp_log (by norm_num : (0:ℝ) < 42)]
    ring
  have ha : Measurable (fun ζ => |Y ζ|) := continuous_abs.measurable.comp hm
  obtain ⟨hi,hb'⟩ := lpNorm_le_add_mul_nat_of_exp_tail p hp ha (fun _ => abs_nonneg _)
    (by positivity) hC.le ht
  refine ⟨hi.mono' hm.aestronglyMeasurable (ae_of_all _ fun _ => le_rfl),?_⟩
  rw [← lpNorm_abs hm.aestronglyMeasurable]
  exact hb'

/-- The time index can depend on the population, but is fixed before
taking the integral. The estimate does not take a supremum over marks. -/
theorem live_second (hH : 0 ≤ H) :
    ∃ A : ℝ, 0 < A ∧ ∀ {f : X → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∀ n j : ℕ, j ≤ NestedSampling.completed n H →
        let Y := fun ζ : DirectNoise X Ω n => sqrt (population n) *
          (directPrediction μ z F f (Slice.past z F j ζ).2 -
            History.liveMean f n j (directHistory z F n ζ))
        MemLp Y 2 (directLaw π μ n) ∧ (∫ ζ, (Y ζ)^2 ∂directLaw π μ n) ≤ A := by
  obtain ⟨C,hC,h⟩ := S.live_lp hH 2 (by decide)
  refine ⟨C^2,by positivity,fun {f} hf hb n j hj => ?_⟩
  intro Y
  obtain ⟨hi,hl⟩ := h hf hb n j hj
  rw [← lpNorm_two_sq_eq_integral_sq _ (S.live_measurable hf hb n j)]
  simp only [Nat.cast_ofNat] at hi hl
  exact ⟨hi,pow_le_pow_left₀ lpNorm_nonneg hl 2⟩

end SectionRun
end ParticleReview.Growing
