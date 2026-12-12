module

public import PriorMass

/-! # Distribution of the current cutoff before the first deletion -/

@[expose] public section

noncomputable section
open MeasureTheory Set

namespace NestedSampling
variable {d : ℕ}

/-- At event zero the current cutoff is the maximum of the initial masses. -/
theorem measurable_currentMass_zero (M : Model d) (n : ℕ) :
    Measurable (fun ω => currentMass M n ω 0) := by
  let f (i : Label n) (ω : Noise M.toSamplerData n) := M.mass (ω.1 i)
  have hf (i : Label n) : Measurable (f i) :=
    M.measurable_mass.comp ((measurable_pi_apply i).comp measurable_fst)
  convert Finset.measurable_sup' Finset.univ_nonempty (fun i _ => hf i) using 1
  ext ω
  exact (Finset.sup'_apply Finset.univ_nonempty f ω).symm

/-- An event imposed separately on every initial label is a product rectangle.
All subsequent event draws integrate to one. -/
private theorem runLaw_all_initial_masses (M : Model d) (n : ℕ) (s : Set ℝ)
    (hs : MeasurableSet s) :
    (runLaw M.toSamplerData n).real {ω | ∀ i, M.mass (ω.1 i) ∈ s} =
      (volume.restrict (Ioo (0 : ℝ) 1)).real s ^ (n + 2) := by
  have hevent : {ω : Noise M.toSamplerData n | ∀ i, M.mass (ω.1 i) ∈ s} =
      (univ.pi fun _ : Label n => M.mass ⁻¹' s) ×ˢ univ := by
    ext ω
    simp [Set.mem_pi]
  rw [hevent, measureReal_def, runLaw, Measure.prod_prod, measure_univ, mul_one,
    Measure.pi_pi, Finset.prod_const, Finset.card_univ, Fintype.card_fin, ENNReal.toReal_pow]
  rw [← Measure.map_apply M.measurable_mass hs, M.map_mass]
  rfl

private theorem unitInterval_real_Iio {a : ℝ} (ha : a ∈ Icc 0 1) :
    (volume.restrict (Ioo (0 : ℝ) 1)).real (Iio a) = a := by
  rw [measureReal_def, Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo,
    min_eq_left ha.2, Real.volume_Ioo, sub_zero, ENNReal.toReal_ofReal ha.1]

/-- In row n the N = n+2 independent initial masses give CDF a^N on [0,1]. -/
theorem runLaw_real_currentMass_zero_le (M : Model d) (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | currentMass M n ω 0 ≤ a} = a ^ (n + 2) := by
  have h := runLaw_all_initial_masses M n (Iic a) measurableSet_Iic
  rw [← measureReal_congr Iio_ae_eq_Iic, unitInterval_real_Iio ha] at h
  simpa [currentMass, live, Finset.sup'_le_iff] using h

/-- The same CDF holds with a strict cutoff at both endpoints and throughout [0,1]. -/
theorem runLaw_real_currentMass_zero_lt (M : Model d) (n : ℕ) {a : ℝ} (ha : a ∈ Icc 0 1) :
    (runLaw M.toSamplerData n).real {ω | currentMass M n ω 0 < a} = a ^ (n + 2) := by
  have h := runLaw_all_initial_masses M n (Iio a) measurableSet_Iio
  rw [unitInterval_real_Iio ha] at h
  simpa [currentMass, live, Finset.sup'_lt_iff] using h

/-- The initial current cutoff is positive almost surely and is bounded above by one. -/
theorem ae_currentMass_zero_mem_Ioc (M : Model d) (n : ℕ) :
    ∀ᵐ ω ∂runLaw M.toSamplerData n, currentMass M n ω 0 ∈ Ioc 0 1 := by
  have hzero := runLaw_real_currentMass_zero_le M n (a := 0) (by simp)
  have hpos : ∀ᵐ ω ∂runLaw M.toSamplerData n, 0 < currentMass M n ω 0 := by
    rw [ae_iff]
    simpa [not_lt, ← measureReal_eq_zero_iff] using hzero
  filter_upwards [hpos] with ω hω
  exact ⟨hω, Finset.sup'_le _ _ fun i _ => (M.mass_lt_one _).le⟩

end NestedSampling
