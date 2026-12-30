module

public import ParticleGrowingTransferDefs

/-! # Changing the simulator without changing the history law

The two direct samplers may have different event spaces. Their histories
include the fresh deletion orders used to read every deleted mark. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
namespace ParticleReview.Growing
open Pool Location

variable {E : Type*} {Ω Λ : ℕ → Type*} [MeasurableSpace E] [∀ n, MeasurableSpace (Ω n)]
    [∀ n, MeasurableSpace (Λ n)]
    {π : Measure E} [IsProbabilityMeasure π] {μ : ∀ n, Measure (Ω n)} [∀ n, IsProbabilityMeasure (μ n)]
    {ν : ∀ n, Measure (Λ n)} [∀ n, IsProbabilityMeasure (ν n)]
    {z L u : E → ℝ} {F : ∀ n, ℝ → E → Ω n → E} {G : ∀ n, ℝ → E → Λ n → E} {δ t α β V W : ℝ}

def SameLaw (π : Measure E) (μ : ∀ n, Measure (Ω n)) (ν : ∀ n, Measure (Λ n)) (z : E → ℝ)
    (F : ∀ n, ℝ → E → Ω n → E) (G : ∀ n, ℝ → E → Λ n → E) : Prop :=
  ∀ n, IdentDistrib (directHistory z (F n) n) (directHistory z (G n) n)
    (directLaw π (μ n) n) (directLaw π (ν n) n)

namespace SameLaw

theorem stop (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Λ n => G n t.1 t.2.1 t.2.2))
    (hs : RowStop π μ z F L δ t) : RowStop π ν z G L δ t := by
  have he (n : ℕ) : IdentDistrib (directIndex z (F n) L δ n) (directIndex z (G n) L δ n)
      (directLaw π (μ n) n) (directLaw π (ν n) n) :=
    (h n).comp (History.measurable_index hz hL δ n)
  refine ⟨hs.positive,hs.crossing,hs.before,hs.after,
    fun n => (History.measurable_index hz hL δ n).comp (measurable_directHistory hz (hG n) n),
    hs.miss.congr (fun n => (he n).measure_mem_eq (measurableSet_singleton 0)),
    fun ε hε => (hs.consistent ε hε).congr (fun n => ?_)⟩
  exact (he n).measure_mem_eq (s := {k : ℕ | ε ≤ |(k : ℝ) / population n - t|})
    (Set.to_countable _).measurableSet

theorem transfer {moments : Bool} (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Λ n => G n t.1 t.2.1 t.2.2))
    (hu : Measurable u) (hr : Reports moments π μ z F L u δ t α β V W) :
    Reports moments π ν z G L u δ t α β V W := by
  let T := fun (J : ∀ n, History E n → ℕ) =>
    Report moments (fun n => directLaw π (μ n) n) (fun n ζ => History.total z u n
      (J n (directHistory z (F n) n ζ)) (directHistory z (F n) n ζ)) α V ∧
    Report moments (fun n => directLaw π (μ n) n) (fun n ζ => History.posterior z L u n
      (J n (directHistory z (F n) n ζ)) (directHistory z (F n) n ζ)) β W
  let S := fun (J : ∀ n, History E n → ℕ) =>
    Report moments (fun n => directLaw π (ν n) n) (fun n ζ => History.total z u n
      (J n (directHistory z (G n) n ζ)) (directHistory z (G n) n ζ)) α V ∧
    Report moments (fun n => directLaw π (ν n) n) (fun n ζ => History.posterior z L u n
      (J n (directHistory z (G n) n ζ)) (directHistory z (G n) n ζ)) β W
  have hm := fun n => measurable_directHistory hz (hG n) n
  have tr {c v : ℝ} (R : ∀ n, History E n → ℝ) (hR : ∀ n, Measurable (R n))
      (ref : Report moments (fun n => directLaw π (μ n) n)
        (fun n ζ => R n (directHistory z (F n) n ζ)) c v) :
      Report moments (fun n => directLaw π (ν n) n)
        (fun n ζ => R n (directHistory z (G n) n ζ)) c v := by
    cases moments
    · refine ⟨fun n => (hR n).comp (hm n), ⟨fun n =>
        (measurable_const.mul (((hR n).comp (hm n)).sub measurable_const)).aemeasurable,
        aemeasurable_id, ref.2.tendsto.congr ?_⟩⟩
      intro n
      have hf : Measurable (fun y : ℝ => Real.sqrt (population n) * (y - c)) :=
        measurable_const.mul (measurable_id.sub measurable_const)
      exact Subtype.ext (((h n).comp (hR n)).comp hf).map_eq
    · exact report_of_history h hm (R := R) hR (fun _ _ => rfl) ref
  have both (J : ∀ n, History E n → ℕ) (hj : ∀ n, Measurable (J n))
      (ref : T J) : S J :=
    ⟨tr (fun n P => History.total z u n (J n P) P)
      (fun n => History.measurable_total_index hz hu (hj n)) ref.1,
    tr (fun n P => History.posterior z L u n (J n P) P)
      (fun n => History.measurable_posterior_index hz hL hu (hj n)) ref.2⟩
  exact ⟨both _ (History.measurable_index hz hL δ) hr.1, fun b hb =>
    both _ (fun n => History.measurable_deadline hz hL δ (b n) n) (hr.2 b hb)⟩

theorem reports (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Λ n => G n t.1 t.2.1 t.2.2))
    (hu : Measurable u) (hr : RowReports π μ z F L u δ t α β V W) :
    RowReports π ν z G L u δ t α β V W :=
  h.transfer hz hL hG hu hr

theorem weakReports (h : SameLaw π μ ν z F G) (hz : Measurable z) (hL : Measurable L)
    (hG : ∀ n, Measurable (fun t : ℝ × E × Λ n => G n t.1 t.2.1 t.2.2))
    (hu : Measurable u) (hr : WeakReports π μ z F L u δ t α β V W) :
    WeakReports π ν z G L u δ t α β V W :=
  h.transfer hz hL hG hu hr

end SameLaw
end ParticleReview.Growing
