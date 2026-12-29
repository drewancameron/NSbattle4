module

public import ParticleGrowingBase

/-! # One deletion per batch gives the original primitive row law

Project the unique block in every event without changing the initial cloud,
tie orders, parent indices or proposal streams. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Growing
variable {d : ℕ} (M : Model d) (n : ℕ)

def singleEvent (e : Event M (0 : Width n)) : EventNoise M.toSamplerData n :=
  (e.1,e.2 0)

theorem singleEvent_preserving :
    MeasurePreserving (singleEvent M n) (eventLaw M (0 : Width n))
      (NestedSampling.eventLaw M.toSamplerData n) :=
  (MeasurePreserving.id (uniformFinite (OrderCode n))).prod
    (measurePreserving_eval (fun _ : Slot (0 : Width n) => blockLaw M (0 : Width n)) 0)

def singleNoise (ω : Noise M (0 : Width n)) : NestedSampling.Noise M.toSamplerData n :=
  (ω.1,fun j => singleEvent M n (ω.2 j))

theorem singleNoise_preserving :
    MeasurePreserving (singleNoise M n) (runLaw M (0 : Width n))
      (NestedSampling.runLaw M.toSamplerData n) := by
  have h := singleEvent_preserving M n
  have hs : MeasurePreserving (fun x : ℕ → Event M (0 : Width n) =>
      fun j => singleEvent M n (x j))
      (Measure.infinitePi fun _ : ℕ => eventLaw M (0 : Width n))
      (Measure.infinitePi fun _ : ℕ => NestedSampling.eventLaw M.toSamplerData n) := by
    refine ⟨Measurable.of_eval fun j => h.measurable.comp (measurable_pi_apply j), ?_⟩
    rw [Measure.infinitePi_map_pi (f := fun _ => singleEvent M n) _ (fun _ => h.measurable)]
    simp only [h.map_eq]
  exact (MeasurePreserving.id (Measure.pi fun _ : Label n => M.toSamplerData.prior)).prod hs

end ParticleReview.Growing
