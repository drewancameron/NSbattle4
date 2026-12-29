module

public import ParticleRareHistory

/-! # Largest energy in the live cloud after a completed event -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- Largest value of a state function among all current labels. -/
def timeEnergyMax (E : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ) : ℝ :=
  Finset.univ.sup' Finset.univ_nonempty (fun i => E (live M.toSamplerData n ω j i))

theorem le_timeEnergyMax (E : Point d → ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (j : ℕ) (i : Label n) :
    E (live M.toSamplerData n ω j i) ≤ timeEnergyMax M E n ω j :=
  Finset.le_sup' (fun a => E (live M.toSamplerData n ω j a)) (Finset.mem_univ i)

theorem timeEnergyMax_le (E : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (j : ℕ)
    {a : ℝ} (h : ∀ i, E (live M.toSamplerData n ω j i) ≤ a) :
    timeEnergyMax M E n ω j ≤ a :=
  Finset.sup'_le _ _ (fun i _ => h i)

theorem measurable_timeEnergyMax {E : Point d → ℝ} (hE : Measurable E) (n j : ℕ) :
    Measurable[completedFiltration M.toSamplerData n j] (fun ω => timeEnergyMax M E n ω j) := by
  let : MeasurableSpace (Noise M.toSamplerData n) := completedFiltration M.toSamplerData n j
  have hm (i : Label n) : Measurable (fun ω => E (live M.toSamplerData n ω j i)) :=
    hE.comp ((measurable_pi_apply i).comp (Rare.live_completed M.toSamplerData n j))
  exact (Continuous.finset_sup'_apply (s := Finset.univ) Finset.univ_nonempty
    (fun (i : Label n) _ => continuous_apply (A := fun _ : Label n => ℝ) i)).measurable.comp
      (Measurable.of_eval hm)

theorem timeEnergyMax_succ_le (E : Point d → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n)
    (j : ℕ) {a : ℝ} (ha : 0 ≤ a)
    (hb : E (birth M.toSamplerData n ω (j+1)) ≤ timeEnergyMax M E n ω j + a) :
    timeEnergyMax M E n ω (j+1) ≤ timeEnergyMax M E n ω j + a := by
  let D := M.toSamplerData
  let v := victim D (live D n ω j) (ω.2 j).1
  refine Finset.sup'_le _ _ fun i _ => ?_
  by_cases hi : i = v
  · rw [hi,live,Function.update_self]
    exact hb
  rw [live,Function.update_of_ne hi]
  exact (le_timeEnergyMax M E n ω j i).trans (le_add_of_nonneg_right ha)

end ParticleReview.Shrinking
