module

public import ParticleHardCloud
public import ParticleHardCut

/-! # A first-event witness under the native target law

For three initial labels the uniform parent index has two choices.
The cloud event concerns the initial coordinates only, so intersecting
it with parent index zero costs exactly one half of its mass. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set
namespace ParticleReview.Hard
open CurvedRidge

theorem cloud_bound :
    ENNReal.ofReal (1/262144) ≤
      prior {c | r (bandTime (3/8)) ≤ RandomRank.scoreRank prior score c} *
        (prior core * prior core) := by
  have hu := ENNReal.ofReal_le_ofReal outer_mass_bound
  rw [ofReal_measureReal] at hu
  refine le_trans ?_ (mul_le_mul_left hu (prior core * prior core))
  rw [core_mass,← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/256),
    ← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/4)]
  norm_num

variable {d : ℕ} (M : Model d) {A : Set (Label 1 → ℝ × ℝ)}

private theorem parent_law :
    MeasurePreserving (fun w : ℕ → EventNoise M.toSamplerData 1 => (w 0).2.1)
      (Measure.infinitePi fun _ : ℕ => eventLaw M.toSamplerData 1) (uniformFinite (Fin 2)) := by
  have he : MeasurePreserving (fun e : EventNoise M.toSamplerData 1 => e.2.1)
      (eventLaw M.toSamplerData 1) (uniformFinite (Fin 2)) := by
    unfold eventLaw
    exact measurePreserving_fst.comp measurePreserving_snd
  exact he.comp (measurePreserving_eval_infinitePi (fun _ : ℕ => eventLaw M.toSamplerData 1) 0)

theorem parent_mass (_hA : MeasurableSet A) :
    Menu.targetLaw M prior 1 {ζ | ζ.1 ∈ A ∧ (ζ.2 0).2.1 = 0} =
      Measure.pi (fun _ : Label 1 => prior) A * ENNReal.ofReal (1/2) := by
  let G := fun w : ℕ → EventNoise M.toSamplerData 1 => (w 0).2.1
  change Menu.targetLaw M prior 1 (A ×ˢ (G ⁻¹' {0})) = _
  have h : uniformFinite (Fin 2) {0} = ENNReal.ofReal (1/2) := by
    rw [ENNReal.ofReal_div_of_pos (by norm_num : (0:ℝ) < 2)]
    norm_num [uniformFinite,Measure.uniformOfFinset_apply]
    rw [show (Finset.univ.filter (fun x : Fin 2 => x = 0)).card = 1 by decide]
    norm_num
  rw [Menu.targetLaw,Measure.prod_prod,(parent_law M).measure_preimage
    (measurableSet_singleton 0).nullMeasurableSet,h]

theorem parent_event (hA : MeasurableSet A)
    (hm : ENNReal.ofReal (1/262144) ≤ Measure.pi (fun _ : Label 1 => prior) A) :
    ∃ B : Set (Menu.TargetNoise M (ℝ × ℝ) 1), MeasurableSet B ∧
      ENNReal.ofReal (1/524288) ≤ Menu.targetLaw M prior 1 B ∧
      ∀ ζ ∈ B, ζ.1 ∈ A ∧ (ζ.2 0).2.1 = 0 := by
  refine ⟨{ζ | ζ.1 ∈ A ∧ (ζ.2 0).2.1 = 0},?_,?_,fun _ h => h⟩
  · exact hA.prod ((parent_law M).measurable (measurableSet_singleton 0))
  rw [parent_mass M hA]
  refine le_trans ?_ (mul_le_mul_left hm _)
  rw [← ENNReal.ofReal_mul (by norm_num : (0:ℝ) ≤ 1/262144)]
  norm_num

end ParticleReview.Hard
