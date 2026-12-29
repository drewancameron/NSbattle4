module

public import ParticleAdaptivePhysicalSup
public import ParticleAdaptiveTaylor

/-! # Uniform moments of the physical mass and clock fluctuations

Both conventions use the same bound for the scaled mass. For the clocks
the supremum of the Taylor remainder is added on the original run before
taking the row norm. The proof also gives positivity at all finite indices.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} {H c C : ℝ}
variable (S : AdaptiveRule M) (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)

include hc hcC hS in
/-- At all finite indices on one run, including zero, both logs have
positive arguments almost surely. Each horizon can use its own envelope. -/
theorem physical_positiveCutoffs : S.PositiveCutoffs := by
  apply S.positiveCutoffs
  intro H hH
  obtain ⟨E,_⟩ := S.movingCut_inputs κ hc hcC hS hH
  exact ⟨E⟩

private theorem cutoff_cases (h : CutoffKind) (n : ℕ) (ω : Noise M.toSamplerData n)
    (t : ℝ) :
    S.cutoffAt h n ω t = S.currentMass n ω (completed n t) ∨
      S.cutoffAt h n ω t = S.revealedMass n ω (completed n t) := by
  cases h
  · exact .inl rfl
  · exact .inr rfl

include hc hcC hS

/-- G5.44. On the current or revealed path, take the time supremum
of the scaled error before the Lᵖ norm, including a partial final cell. -/
theorem scaledMass_sup_moment_order (h : CutoffKind) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp (supError H (S.scaledMass h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (S.scaledMass h n)) p (runLaw M.toSamplerData n) ≤ B := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  obtain ⟨B,hB,hb⟩ := S.scaledCurrentCutoff_moments_order _ E hsel p hp hH
  refine ⟨B+1,by positivity,fun n => ?_⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let U := S.scaledCurrentCutoffSup n H + (fun _ => 1)
  have hU : MemLp U p (runLaw M.toSamplerData n) := (hb n).1.add (memLp_const _)
  have hdom (ω) : ‖supError H (S.scaledMass h n) ω‖ ≤ U ω := by
    unfold supError
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    apply ciSup_le
    intro t
    rw [scaledMass,abs_mul,abs_of_nonneg (sqrt_nonneg _)]
    exact S.scaled_physicalMass_sub_r_le n ω t.2 (S.cutoff_cases h n ω t)
  refine ⟨hU.mono' (S.scaledMass_sup h n hH).1.aestronglyMeasurable (ae_of_all _ hdom),
    (lpNorm_mono_real hU hdom).trans ?_⟩
  apply (lpNorm_add_le (hb n).1 (by exact_mod_cast hp : 1 ≤ (p : ENNReal))).trans
  exact add_le_add (hb n).2.1 (by simp [hp.ne'])

/-- G5.44 and G5.51. The clock supremum has all integer moments uniformly in the row,
including on runs where the terminal mass is below half the fluid minimum. -/
theorem scaledLogClock_sup_moment_order (h : CutoffKind) (hH : 0 ≤ H) (p : ℕ) (hp : 0 < p) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ n,
      MemLp (supError H (S.scaledLogClock h n)) p (runLaw M.toSamplerData n) ∧
      lpNorm (supError H (S.scaledLogClock h n)) p (runLaw M.toSamplerData n) ≤ B := by
  obtain ⟨E,hsel⟩ := S.movingCut_inputs κ hc hcC hS hH
  obtain ⟨A,hA,ha⟩ := S.clockTaylorBound_moment _ E hsel hH p hp
  obtain ⟨B,hB,hb⟩ := S.scaledMass_sup_moment_order κ hc hcC hS h hH p hp
  refine ⟨A + exp H * B,by positivity,fun n => ?_⟩
  let : Nonempty (ClockInterval H) := ⟨⟨0,le_rfl,hH⟩⟩
  let μ := runLaw M.toSamplerData n
  let U := supError H (S.scaledMass h n)
  let V := supError H (S.scaledLogClock h n)
  let W := S.clockTaylorBound n H + exp H • U
  have hW : MemLp W p μ := (ha n).1.add ((hb n).1.const_smul _)
  have hdom : ∀ᵐ ω ∂μ, ‖V ω‖ ≤ W ω := by
    filter_upwards [S.ae_clockTaylor_le E hH n] with ω hω
    unfold V supError
    rw [Real.norm_of_nonneg (Real.iSup_nonneg fun _ : ClockInterval H => abs_nonneg _)]
    apply ciSup_le
    intro t
    have ht : |S.logTaylorError h n ω t| ≤ S.clockTaylorBound n H ω :=
      hω t t.2 _ (S.cutoff_cases h n ω t)
    have hm : |S.scaledMass h n ω t| ≤ U ω := (S.scaledMass_sup h n hH).2 ω t t.2
    have he : S.scaledLogClock h n ω t =
        S.logTaylorError h n ω t - exp t * S.scaledMass h n ω t := by
      rw [logTaylorError,r,exp_neg,div_inv_eq_mul,mul_comm (exp _),add_sub_cancel_right]
    rw [he]
    apply (abs_sub ..).trans
    rw [abs_mul,abs_of_pos (exp_pos _)]
    exact add_le_add ht (mul_le_mul (exp_le_exp.mpr t.2.2) hm (abs_nonneg _) (exp_pos _).le)
  have hm : AEStronglyMeasurable V μ := (S.scaledLogClock_sup h n hH).1.aestronglyMeasurable
  refine ⟨hW.mono' hm hdom, ?_⟩
  calc
    lpNorm V p μ ≤ lpNorm W p μ :=
      ENNReal.toReal_mono hW.eLpNorm_ne_top (eLpNorm_mono_ae_real hm hdom)
    _ ≤ lpNorm (S.clockTaylorBound n H) p μ + lpNorm (exp H • U) p μ :=
      lpNorm_add_le (ha n).1 (by exact_mod_cast hp : 1 ≤ (p : ENNReal))
    _ ≤ _ := by
      rw [lpNorm_const_smul,coe_nnnorm,Real.norm_eq_abs,abs_of_pos (exp_pos _)]
      have hs : 1 ≤ sqrt (population n) :=
        Real.one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
      exact add_le_add ((ha n).2.trans (div_le_self hA hs))
        (mul_le_mul_of_nonneg_left (hb n).2 (exp_pos _).le)

end ParticleReview.AdaptiveRule
