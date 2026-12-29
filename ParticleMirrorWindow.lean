module

public import ParticleMirrorDensity
public import ParticleG4

/-! # Limiting pair counts and the change of slope at log 2

These results concern the population limit at each fixed terminal
time. They do not exchange the population limit with a difference
quotient at levels depending on the row. -/

@[expose] public section
noncomputable section
open MeasureTheory Real Set NestedSampling
namespace ParticleReview

variable {d : ℕ} (M : Model d) {b : ℝ}

/-- Deterministic limit of the ordered distinct same-founder count
with weight 1/(N-1). -/
def mirrorPairLimit (b : ℝ) :=
  splitIntegral (mirrorSchedule M) 0 b (fun _ => 1) (fun _ => 1)

theorem mirrorPairLimit_left (hT : M.T = 1) (hb : 0 ≤ b) (hB : b ≤ log 2) :
    mirrorPairLimit M b = mirrorTotal b := by
  rw [mirrorPairLimit,splitIntegral_unit_zero _ (mirrorSchedule_reversible M) hb,
    mirror_cutVariance M hT hb hB,mirrorVariance_eq,sub_add_cancel]

theorem mirrorPairLimit_right (hT : M.T = 1) (hb : log 2 ≤ b) :
    mirrorPairLimit M b = mirrorRightTotal b := by
  obtain ⟨hl,hu⟩ := mirrorExit_mem hb
  have h := hl.trans hu
  have hi : IntegrableOn (mirrorSplitDensity M b) (Ioo 0 b) :=
    (family_target_split _ (mirrorSchedule_reversible M) h le_rfl measurable_const measurable_const
      (fun _ => abs_one.le) (fun _ => abs_one.le)).1
  have h₁ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hl).mpr
    (hi.mono_set (Ioo_subset_Ioo le_rfl hu))
  have h₂ := (intervalIntegrable_iff_integrableOn_Ioo_of_le hu).mpr
    (hi.mono_set (Ioo_subset_Ioo hl le_rfl))
  change (∫ s in Ioo 0 b, mirrorSplitDensity M b s) = _
  rw [← integral_Ioc_eq_integral_Ioo,← intervalIntegral.integral_of_le h,
    ← intervalIntegral.integral_add_adjacent_intervals h₁ h₂,mirrorRightTotal]
  congr 1
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hl]
    exact fun s hs => mirrorSplitDensity_right M hT hb hs.1 hs.2
  · apply intervalIntegral.integral_congr
    rw [uIcc_of_le hu]
    exact fun s hs => mirrorSplitDensity_copy M hT hb hs.1 hs.2

theorem mirror_cutVariance_right (hT : M.T = 1) (hb : log 2 ≤ b) :
    cutVariance (mirrorSchedule M) b = mirrorRightTotal b - b := by
  rw [← mirrorPairLimit_right M hT hb,mirrorPairLimit,
    splitIntegral_unit_zero _ (mirrorSchedule_reversible M)
      ((log_nonneg (by norm_num : (1:ℝ) ≤ 2)).trans hb),add_sub_cancel_right]

/-- The derivatives are one-sided in terminal time after taking the
population limit. Their difference is 31/12. -/
theorem mirrorPairLimit_slopes (hT : M.T = 1) :
    HasDerivWithinAt (mirrorPairLimit M) (mirrorDensity (log 2))
      (Icc 0 (log 2)) (log 2) ∧
    HasDerivWithinAt (mirrorPairLimit M) (mirrorDensity (log 2) + 31/12)
      (Ici (log 2)) (log 2) := by
  have h := hasDerivAt_mirrorTotal (log 2)
  have hr : HasDerivAt mirrorRightTotal (mirrorDensity (log 2) + 31/12) (log 2) := by
    simpa only [add_sub_cancel] using h.fun_add mirrorRight_derivative_gap
  constructor
  · exact h.hasDerivWithinAt.congr_of_mem (fun _ hu => mirrorPairLimit_left M hT hu.1 hu.2)
      ⟨log_nonneg (by norm_num),le_rfl⟩
  · exact hr.hasDerivWithinAt.congr_of_mem (fun _ hu => mirrorPairLimit_right M hT hu)
      self_mem_Ici

theorem mirrorPairs_limit (hT : M.T = 1) (hb : 0 ≤ b) :
    RowL2 M (fun n ω => splitPairs (mirrorSchedule M) n ω 0 b (fun _ => 1) (fun _ => 1) -
      if b ≤ log 2 then mirrorTotal b else mirrorRightTotal b) := by
  have he : mirrorPairLimit M b = if b ≤ log 2 then mirrorTotal b else mirrorRightTotal b := by
    split_ifs with hb'
    · exact mirrorPairLimit_left M hT hb hb'
    · exact mirrorPairLimit_right M hT (lt_of_not_ge hb').le
  simp_rw [← he]
  exact splitPairs_zero_rowL2 _ (mirrorSchedule_reversible M) hb measurable_const measurable_const
    (fun _ => abs_one.le) (fun _ => abs_one.le)

end ParticleReview
