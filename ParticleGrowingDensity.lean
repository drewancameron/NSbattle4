module

public import ParticleGrowingFluid
public import FluidUniqueness

/-! # Density of the discrete batch centre

At the right endpoint of a cell the density jumps to the new reciprocal
cutoff inside the strict cut. Outside it keeps its previous value.
Consequently the continuous centre dominates the discrete centre, and
the difference of their unit records controls every bounded Borel mark.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
variable {d n : ℕ} (M : Model d)

def density (k : Width n) : ℕ → Point d → ℝ
  | 0, _ => 1
  | j+1, x => if M.mass x < r (time k (j+1)) then (r (time k (j+1)))⁻¹
      else density k j x

theorem density_flat (k : Width n) (j : ℕ) {x : Point d} (hx : M.mass x < r (time k j)) :
    density M k j x = (r (time k j))⁻¹ := by
  cases j with
  | zero => simp [density, r, time]
  | succ j => rw [density, ite_eq_left hx]

theorem density_bounds (k : Width n) (j : ℕ) (x : Point d) :
    1 ≤ density M k j x ∧ density M k j x ≤ (r (time k j))⁻¹ := by
  induction j with
  | zero => simp [density, time, r]
  | succ j ih =>
    have h := inv_anti₀ (show 0 < r (time k (j+1)) from Real.exp_pos _) (r_time_lt k j).le
    rw [density]
    split
    · exact ⟨ih.1.trans (ih.2.trans h), le_rfl⟩
    · exact ⟨ih.1, ih.2.trans h⟩

/-- The step immediately outside the current grid cut still carries at
least the fraction 1-p of the continuous density there, even at equality. -/
theorem density_outer (k : Width n) (j : ℕ) {x : Point d} (hx : r (time k j) ≤ M.mass x) :
    1 - fraction k ≤ density M k j x * M.mass x := by
  induction j with
  | zero =>
    simp only [time, Nat.cast_zero, zero_mul, r, neg_zero, Real.exp_zero] at hx
    rw [density, one_mul]
    exact (sub_le_self _ (fraction_pos k).le).trans hx
  | succ j ih =>
    rw [density, ite_eq_right hx.not_gt]
    rcases lt_or_ge (M.mass x) (r (time k j)) with h | h
    · rw [density_flat M k j h, inv_mul_eq_div, le_div_iff₀ (show 0 < r (time k j) from Real.exp_pos _), mul_comm]
      rwa [r_time_succ] at hx
    · exact ih h

theorem density_le_recordDensity (k : Width n) (j : ℕ) (x : Point d) :
    density M k j x ≤ recordDensity M (time k j) x := by
  have hu : density M k j x ≤ Real.exp (time k j) := by
    simpa [r,Real.exp_neg] using (density_bounds M k j x).2
  unfold recordDensity
  split_ifs with hx
  · refine le_min hu ?_
    induction j with
    | zero =>
      rw [density, ← one_div]
      exact (le_div_iff₀ hx).mpr (by simpa using (M.mass_lt_one x).le)
    | succ j ih =>
      rw [density]
      split
      · exact inv_anti₀ hx (le_of_lt (by assumption))
      · exact ih (by simpa [r, Real.exp_neg] using (density_bounds M k j x).2)
  · exact hu

theorem measurable_density (k : Width n) (j : ℕ) : Measurable (density M k j) := by
  induction j with
  | zero => exact measurable_const
  | succ j ih =>
    exact Measurable.ite (measurableSet_lt M.measurable_mass measurable_const) measurable_const ih

theorem integrable_density (k : Width n) (j : ℕ) : Integrable (density M k j) M.prior := by
  refine .of_bound (measurable_density M k j).aestronglyMeasurable (r (time k j))⁻¹
    (ae_of_all _ fun x => ?_)
  obtain ⟨hl,hu⟩ := density_bounds M k j x
  rwa [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hl)]

theorem center_eq_integral (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    center M k j f = ∫ x, density M k j x * f x ∂M.prior := by
  induction j with
  | zero => simp [center, density]
  | succ j ih =>
    let a := r (time k (j+1))
    have hi : Integrable (cutTest M a f) M.prior :=
      (Integrable.of_bound hf.aestronglyMeasurable C (ae_of_all _ hb)).indicator
        (measurableSet_lt M.measurable_mass measurable_const)
    have hd : Integrable (fun x => density M k j x * f x) M.prior :=
      (integrable_density M k j).mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)
    rw [center_succ, ih, fluidLiveMean, ← mul_div_assoc, div_eq_mul_inv, mul_comm _ a⁻¹,
      ← mul_assoc, ← integral_const_mul, ← integral_add hd (hi.const_mul _)]
    refine integral_congr_ae (ae_of_all _ fun x => ?_)
    dsimp only [a]
    by_cases hx : M.mass x < r (time k (j+1))
    · rw [density_flat M k j (hx.trans (r_time_lt k j)), density_flat M k (j+1) hx,
        cutTest, ite_eq_left hx]
      rw [r_time_succ]
      have hr : 0 < r (time k j) := Real.exp_pos _
      have hp := sub_pos.mpr (fraction_lt_one k)
      field_simp
      ring
    · simp [density, cutTest, hx]

/-- Sharp total mass discrepancy. The unit mark attains the bound.
There is no continuity requirement on the mark. -/
theorem abs_center_sub_fluidRecordMean_le (k : Width n) (j : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) {C : ℝ} (hb : ∀ x, |f x| ≤ C) :
    |center M k j f - fluidRecordMean M (time k j) f| ≤ (time k j - j * fraction k) * C := by
  let t := time k j
  let u := recordDensity M t
  let v := density M k j
  have hm : Measurable u := Measurable.ite (measurableSet_lt measurable_const M.measurable_mass)
    (measurable_const.min M.measurable_mass.inv) measurable_const
  have hu : Integrable u M.prior := by
    refine .of_bound hm.aestronglyMeasurable (Real.exp t) (ae_of_all _ fun x => ?_)
    have hl := (density_bounds M k j x).1.trans (density_le_recordDensity M k j x)
    rw [Real.norm_eq_abs, abs_of_pos (zero_lt_one.trans_le hl)]
    unfold recordDensity
    split
    · exact min_le_left ..
    · exact le_rfl
  have hv : Integrable v M.prior := integrable_density M k j
  have hU : (∫ x, u x ∂M.prior) = 1+t := by
    have h := (borelInflow_fluidRecordLaw M t).1.mass t ⟨time_nonneg k j, le_rfl⟩
    rw [← setIntegral_one_eq_measureReal, Measure.restrict_univ, integral_fluidRecordLaw] at h
    simpa [fluidRecordMean, u, recordDensity] using h
  have hV : (∫ x, v x ∂M.prior) = 1 + j * fraction k := by
    have h := center_one M k j
    rw [center_eq_integral M k j measurable_const (C := 1) (fun _ => by simp)] at h
    simpa [v] using h
  rw [abs_sub_comm, center_eq_integral M k j hf hb]
  change |(∫ x, u x * f x ∂M.prior) - ∫ x, v x * f x ∂M.prior| ≤ _
  rw [← integral_sub (hu.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb))
    (hv.mul_bdd hf.aestronglyMeasurable (ae_of_all _ hb)), ← Real.norm_eq_abs]
  apply (norm_integral_le_of_norm_le ((hu.sub hv).mul_const C) (ae_of_all _ fun x => ?_)).trans_eq
  · simp only [integral_mul_const, Pi.sub_apply, integral_sub hu hv, hU, hV, add_sub_add_left_eq_sub, t]
  · have h : v x ≤ u x := density_le_recordDensity M k j x
    rw [Real.norm_eq_abs, ← sub_mul, abs_mul, abs_of_nonneg (sub_nonneg.mpr h)]
    exact mul_le_mul_of_nonneg_left (hb x) (sub_nonneg.mpr h)

end ParticleReview.Growing
