module

public import ConditionalBirth

/-! # Live positions for a fixed stream of event draws -/

@[expose] public section

noncomputable section
open MeasureTheory

namespace NestedSampling
variable {d : ℕ}

/-- At each fixed attempt the two possible states are the old state and a fixed translate.
Both avoid any fixed volume-null set whenever the old state has that property. -/
private theorem ae_walk_notMem_of_fixed_noise {α ι : Type*} [MeasurableSpace α]
    (μ : Measure α) (D : SamplerData d) (level : α → ℝ) (steps : ι → Point d × ℝ)
    (js : List ι) (x : α → Point d)
    (hx : ∀ A : Set (Point d), MeasurableSet A → volume A = 0 → ∀ᵐ a ∂μ, x a ∉ A)
    (A : Set (Point d)) (hA : MeasurableSet A) (hnull : volume A = 0) :
    ∀ᵐ a ∂μ, js.foldl (fun z j => attempt D (level a) z (steps j)) (x a) ∉ A := by
  induction js generalizing x with
  | nil => exact hx A hA hnull
  | cons j js ih =>
    apply ih (fun a => attempt D (level a) (x a) (steps j))
    intro B hB hnullB
    let shifted := (fun z : Point d => z + (steps j).1) ⁻¹' B
    have hm : MeasurableSet shifted := hB.preimage (measurable_id.add_const _)
    have hz : volume shifted = 0 := (measure_preimage_add_right volume _ B).trans hnullB
    filter_upwards [hx B hB hnullB, hx shifted hm hz] with a hold hproposal
    dsimp only [attempt]
    split
    · exact hproposal
    · exact hold

/-- With every event draw fixed, almost every initial cloud avoids a prescribed null
set at every live label after k events. The prior density may vanish. -/
theorem ae_live_notMem_of_fixed_noise (D : SamplerData d) (n k : ℕ)
    (e : ℕ → EventNoise D n) (A : Set (Point d)) (hA : MeasurableSet A) (hnull : volume A = 0) :
    ∀ᵐ X ∂Measure.pi (fun _ : Label n => D.prior), ∀ i, live D n (X, e) k i ∉ A := by
  induction k generalizing A with
  | zero =>
    apply ae_all_iff.mpr
    intro i
    rw [ae_iff]
    simpa [live, Function.eval, Set.preimage] using Measure.pi_eval_preimage_null (fun _ : Label n => D.prior)
      (i := i) (withDensity_absolutelyContinuous _ _ hnull)
  | succ k ih =>
    let cloud (X : Label n → Point d) := live D n (X, e) k
    let deletedLabel X := victim D (cloud X) (e k).1
    let seed X := cloud X ((deletedLabel X).succAbove (e k).2.1)
    have hseed (B : Set (Point d)) (hB : MeasurableSet B) (hz : volume B = 0) :
        ∀ᵐ X ∂Measure.pi (fun _ : Label n => D.prior), seed X ∉ B :=
      (ih B hB hz).mono fun X hX => hX _
    have hbirth := ae_walk_notMem_of_fixed_noise _ D (fun X => D.likelihood (cloud X (deletedLabel X)))
      (e k).2.2 (List.finRange D.T) seed hseed A hA hnull
    filter_upwards [ih A hA hnull, hbirth] with X hX hnew
    intro i
    simp only [live, Function.update_apply]
    split
    · exact hnew
    · exact hX i

end NestedSampling
