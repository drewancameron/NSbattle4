module

public import ClockTaylorMoment

/-! # Uniform clock comparison on the original row coupling (G5.51)

The clock discrepancy is the Taylor remainder minus the mass discrepancy
divided by r. The reciprocal is bounded by exp H on the whole interval.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Real Filter
open scoped Topology
namespace NestedSampling
variable {d m l : ℕ} {H : ℝ}

private theorem cutoffMassError_eq_selected (M : Model d) (F : Tests M m l)
    (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    cutoffMassError M h n ω t = fluctuation M F n ω t (massCoord h) +
      r t * fluctuation M F n ω t (.cut F.oneIndex) := by
  cases h <;> simp only [fluctuation, massCoord, observation, centre, F.one_eq,
    fluidLiveMean_one M ht, cutoffMassError]

private theorem bddAbove_massError (M : Model d) (F : Tests M m l)
    (h : CutoffKind) (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    BddAbove (range fun t : ClockInterval H => |cutoffMassError M h n ω t|) := by
  obtain ⟨B,hB⟩ := recordCut_raw_bound M F n H (.inr F.oneIndex)
  refine ⟨scaledCurrentCutoffSup M n H ω + 2 + B, forall_mem_range.mpr fun t => ?_⟩
  rw [cutoffMassError_eq_selected M F h n ω t.2.1]
  apply (abs_add_le ..).trans
  apply add_le_add
  · rw [fluctuation_massCoord, abs_mul, abs_of_nonneg (sqrt_nonneg _)]
    exact scaled_cutoffAt_sub_r_le M h n ω t.2
  · rw [abs_mul,abs_of_pos (show 0 < r t from exp_pos _)]
    exact (mul_le_of_le_one_left (abs_nonneg _)
      (exp_le_one_iff.mpr (neg_nonpos.mpr t.2.1))).trans (hB ω t)

/-- The second-order Taylor estimate suffices for the clock field.
The two cutoffs keep their actual initial values and completed indices. -/
theorem clock_companion_of_taylor (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind)
    (ht : (∀ n, Integrable (fun ω => supError H (clockError M F h n) ω ^ 2)
        (runLaw M.toSamplerData n)) ∧
      ∃ C : ℝ, 0 ≤ C ∧ ∀ᶠ n in atTop,
        errorNorm (runLaw M.toSamplerData n) H 2 (clockError M F h n) ≤
          C / sqrt (population n)) :
    VanishesInL2 M H (fun n ω t => fluctuation M F n ω t (clockCoord h) -
      fluctuation M F n ω t (.cut F.oneIndex)) := by
  obtain ⟨hT, C, _, hC⟩ := ht
  let T n := supError H (clockError M F h n)
  let A n := supError H (cutoffMassError M h n)
  let μ := runLaw M.toSamplerData
  have ht (n) : MemLp (T n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (measurable_sup_clockError M F h n hH).aestronglyMeasurable).mpr (hT n)
  have hte (n) : errorNorm (μ n) H 2 (clockError M F h n) = lpNorm (T n) 2 (μ n) := by
    rw [errorNorm, ← lpNorm_two_sq_eq_integral_sq _ (measurable_sup_clockError M F h n hH),
      Real.pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  obtain ⟨hi, hl⟩ := cutoffMassError_vanishesInL2 M hH h
  have ha (n) : MemLp (A n) 2 (μ n) :=
    (memLp_two_iff_integrable_sq (measurable_sup_cutoffMassError M h n hH).aestronglyMeasurable).mpr (hi n)
  have he (n) : errorNorm (μ n) H 2 (cutoffMassError M h n) = lpNorm (A n) 2 (μ n) := by
    rw [errorNorm, ← lpNorm_two_sq_eq_integral_sq _ (measurable_sup_cutoffMassError M h n hH),
      Real.pow_rpow_inv_natCast lpNorm_nonneg (by norm_num)]
  have hal : Tendsto (fun n => lpNorm (A n) 2 (μ n)) atTop (𝓝 0) := by
    simpa only [← he] using hl
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2 : ℝ) tendsto_natCast_atTop_atTop
  have hd : Tendsto (fun n => C / sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (tendsto_sqrt_atTop.comp hN) _
  refine vanishesInL2_of_uniform_bound M hH (fun n => measurable_sup_clock_sub_cut M F h n hH)
    (fun n => T n + exp H • A n)
    (fun n => (ht n).add ((ha n).const_smul _)) ?_ ?_
  · have hlim := hd.add (hal.const_mul ‖exp H‖)
    rw [mul_zero, add_zero] at hlim
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hlim
      (Eventually.of_forall fun _ => lpNorm_nonneg)
    filter_upwards [hC] with n hn
    refine (lpNorm_add_le (ht n) (by norm_num)).trans (add_le_add ((hte n).symm.le.trans hn) ?_)
    exact le_of_eq (lpNorm_const_smul _ _ _)
  · intro n ω t hs
    have hr : r t ≠ 0 := (exp_pos _).ne'
    have heq : fluctuation M F n ω t (clockCoord h) - fluctuation M F n ω t (.cut F.oneIndex) =
        clockError M F h n ω t - exp t * cutoffMassError M h n ω t := by
      rw [cutoffMassError_eq_selected M F h n ω hs.1, show exp t = (r t)⁻¹ by simp [r,exp_neg]]
      dsimp only [clockError]
      field_simp
      ring
    rw [heq]
    apply (abs_sub ..).trans
    refine add_le_add (le_ciSup (bddAbove_clockError M F h n H ω) ⟨t,hs⟩) ?_
    rw [abs_mul, abs_of_pos (exp_pos _)]
    exact mul_le_mul (exp_le_exp.mpr hs.2) (le_ciSup (bddAbove_massError M F h n H ω) ⟨t,hs⟩)
      (abs_nonneg _) (exp_pos _).le

/-- The physical current and revealed clocks each have the same moving-cut
comparison on the entire horizon, including the initial cell. -/
theorem clock_companion_of_model (M : Model d) (F : Tests M m l) (hH : 0 ≤ H)
    (h : CutoffKind) : VanishesInL2 M H (fun n ω t =>
      let Y := fluctuation M F n ω t
      Y (clockCoord h) - Y (.cut F.oneIndex)) :=
  clock_companion_of_taylor M F hH h (taylor_companion_of_model M F hH h 1 one_pos)

/-- The live comparison is the remaining companion estimate. -/
theorem companionEstimates_iff_live (M : Model d) (F : Tests M m l) (hH : 0 ≤ H) :
    CompanionEstimates M F H ↔ ∀ i, VanishesInL2 M H (fun n ω t =>
      fluctuation M F n ω t (.live i) - correctedCut M F n ω t i) :=
  ⟨fun h => h.live, fun h => ⟨h, mass_companion_of_model M F hH,
    clock_companion_of_model M F hH, taylor_companion_of_model M F hH⟩⟩

end NestedSampling
