module

public import ParticlePoolReports

/-! # Changing the simulator without changing the history law

The two direct samplers may have different event spaces. Their histories
include the fresh deletion orders used to read every deleted mark. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Slice
open Pool Location

variable {E Ω Λ : Type*} [MeasurableSpace E] [MeasurableSpace Ω] [MeasurableSpace Λ]
    {π : Measure E} [IsProbabilityMeasure π] {μ : Measure Ω} [IsProbabilityMeasure μ]
    {ν : Measure Λ} [IsProbabilityMeasure ν]
    {z L u : E → ℝ} {F : ℝ → E → Ω → E} {G : ℝ → E → Λ → E} {δ t α β V W : ℝ}

def SameLaw (π : Measure E) (μ : Measure Ω) (ν : Measure Λ) (z : E → ℝ)
    (F : ℝ → E → Ω → E) (G : ℝ → E → Λ → E) : Prop :=
  ∀ n, IdentDistrib (directHistory z F n) (directHistory z G n)
    (directLaw π μ n) (directLaw π ν n)

namespace SameLaw

theorem stop (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : Measurable (fun t : ℝ × E × Λ => G t.1 t.2.1 t.2.2))
    (hs : DirectStop π μ z F L δ t) : DirectStop π ν z G L δ t := by
  have he (n : ℕ) : IdentDistrib (directIndex z F L δ n) (directIndex z G L δ n)
      (directLaw π μ n) (directLaw π ν n) :=
    (h n).comp (History.measurable_index hz hL δ n)
  refine ⟨hs.positive,hs.crossing,hs.before,hs.after,
    fun n => (History.measurable_index hz hL δ n).comp (measurable_directHistory hz hG n),
    hs.miss.congr (fun n => (he n).measure_mem_eq (measurableSet_singleton 0)),
    fun ε hε => (hs.consistent ε hε).congr (fun n => ?_)⟩
  exact (he n).measure_mem_eq (s := {k : ℕ | ε ≤ |(k : ℝ) / population n - t|})
    (Set.to_countable _).measurableSet

theorem reports (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : Measurable (fun t : ℝ × E × Λ => G t.1 t.2.1 t.2.2))
    (hu : Measurable u) (hr : DirectReports π μ z F L u δ t α β V W) :
    DirectReports π ν z G L u δ t α β V W := by
  let T := fun (J : ∀ n, History E n → ℕ) =>
    Mix.Report (directLaw π μ) (fun n ζ => History.total z u n
      (J n (directHistory z F n ζ)) (directHistory z F n ζ)) α V ∧
    Mix.Report (directLaw π μ) (fun n ζ => History.posterior z L u n
      (J n (directHistory z F n ζ)) (directHistory z F n ζ)) β W
  let S := fun (J : ∀ n, History E n → ℕ) =>
    Mix.Report (directLaw π ν) (fun n ζ => History.total z u n
      (J n (directHistory z G n ζ)) (directHistory z G n ζ)) α V ∧
    Mix.Report (directLaw π ν) (fun n ζ => History.posterior z L u n
      (J n (directHistory z G n ζ)) (directHistory z G n ζ)) β W
  have hm := measurable_directHistory hz hG
  have both (J : ∀ n, History E n → ℕ) (hj : ∀ n, Measurable (J n))
      (ref : T J) : S J :=
    ⟨report_of_history h hm (R := fun n P => History.total z u n (J n P) P)
      (fun n => History.measurable_total_index hz hu (hj n)) (fun _ _ => rfl) ref.1,
    report_of_history h hm (R := fun n P => History.posterior z L u n (J n P) P)
      (fun n => History.measurable_posterior_index hz hL hu (hj n)) (fun _ _ => rfl) ref.2⟩
  exact ⟨both _ (History.measurable_index hz hL δ) hr.1, fun b hb =>
    both _ (fun n => History.measurable_deadline hz hL δ (b n) n) (hr.2 b hb)⟩

end SameLaw
end ParticleReview.Slice
