module

public import ParticleAdaptiveHit

/-! # Simultaneous strict clearance on adaptive rows -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

theorem miss_le_cutoffSup {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (n : ℕ) (ω : Noise M.toSamplerData n) (hm : r B ≤ S.currentMass n ω (completed n H)) :
    Real.sqrt (population n) * (r B - r H) ≤ S.scaledCurrentCutoffSup n H ω := by
  apply le_trans _ (S.le_scaledCurrentCutoffSup n ω (show H ∈ Icc 0 H from
    ⟨hB.trans hH.le,le_rfl⟩))
  exact mul_le_mul_of_nonneg_left ((sub_le_sub hm le_rfl).trans (le_abs_self _)) (Real.sqrt_nonneg _)

/-- A1. The cap can fail, but its failure probability has arbitrarily high
polynomial decay for fixed B strictly below the horizon. -/
theorem hit_failure_bound (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | r B ≤ S.currentMass n ω (completed n H)} ≤
        C / Real.sqrt (population n)^p := by
  have hH0 := hB.trans hH.le
  have hinputs : ∃ _ : S.Envelope H, S.Selects (clippedFamily M hc hcC hH0) H := by
    rcases hA with rfl | rfl
    · exact ⟨clippedEnvelope M hc hcC κ hH0, clippedSelects M hc hcC κ hH0⟩
    · exact ⟨oracleEnvelope M hc hcC κ hH0, oracleSelects M hc hcC κ hH0⟩
  obtain ⟨E,hsel⟩ := hinputs
  obtain ⟨K,hK,hm⟩ := S.scaledCurrentCutoff_moments_order _ E hsel p hp (hB.trans hH.le)
  have hr : 0 < r B - r H := sub_pos.mpr (Real.exp_lt_exp.mpr (neg_lt_neg hH))
  refine ⟨K^p / (r B-r H)^p, by positivity, ?_⟩
  intro n
  let μ := runLaw M.toSamplerData n
  let X := S.scaledCurrentCutoffSup n H
  let s := Real.sqrt (population n)
  have hs : 0 < s := by dsimp [s,population]; positivity
  have hx : MemLp X p μ := (hm n).1
  have hlim : (∫ ω, ‖X ω‖ ^ p ∂μ) ≤ K^p := by
    have hh := pow_le_pow_left₀ lpNorm_nonneg (hm n).2.1 p
    rw [lpNorm_eq_integral_norm_rpow_toReal (by positivity) (by simp) hx.aestronglyMeasurable,
      ENNReal.toReal_natCast] at hh
    simp only [Real.rpow_natCast] at hh
    rwa [Real.rpow_inv_natCast_pow (integral_nonneg fun _ => pow_nonneg (norm_nonneg _) _) hp.ne'] at hh
  rw [le_div_iff₀ (pow_pos hs _),le_div_iff₀ (pow_pos hr _),mul_assoc,← mul_pow,mul_comm]
  apply le_trans _ ((mul_meas_ge_le_integral_of_nonneg
    (ae_of_all _ fun ω => pow_nonneg (norm_nonneg (X ω)) p)
      (hx.integrable_norm_pow hp.ne') ((s*(r B-r H))^p)).trans hlim)
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  refine measureReal_mono ?_ (measure_ne_top _ _)
  intro ω hω
  exact pow_le_pow_left₀ (by positivity : 0 ≤ s*(r B-r H))
    ((miss_le_cutoffSup S hB hH n ω hω).trans (le_abs_self _)) p

/-- Success includes first clearance at the last allowed event. -/
def hitSuccess (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : Bool :=
  decide (S.currentMass n ω (completed n H) < r b)

theorem hitSuccess_iff (H b : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    hitSuccess S H b n ω = true ↔ ∃ j ≤ completed n H, S.currentMass n ω j < r b := by
  rw [hitSuccess, decide_eq_true_iff]
  exact ⟨fun h => ⟨_, le_rfl, h⟩,fun ⟨_,hj,h⟩ => (S.antitone_currentMass n ω hj).trans_lt h⟩

theorem measurable_hitSuccess (H b : ℝ) (n : ℕ) : Measurable (hitSuccess S H b n) := by
  classical
  have he : hitSuccess S H b n = fun ω =>
      if S.currentMass n ω (completed n H) < r b then true else false := by
    funext ω
    simp [hitSuccess]
  rw [he]
  exact Measurable.ite (measurable_hit_success S H b n) measurable_const measurable_const

theorem hit_failure_set {B : ℝ} (hB : 0 ≤ B) (H : ℝ) (n : ℕ) :
    {ω | ∃ b ∈ Icc 0 B, hitSuccess S H b n ω = false} =
      {ω | r B ≤ S.currentMass n ω (completed n H)} := by
  ext ω
  simp only [mem_ofPred_eq, hitSuccess, decide_eq_false_iff_not, not_lt]
  exact ⟨fun ⟨_,hb,h⟩ => (Real.exp_le_exp.mpr (neg_le_neg hb.2)).trans h,
    fun h => ⟨B,⟨hB,le_rfl⟩,h⟩⟩

/-- All levels, even when selected on the same run, clear simultaneously
except on an event of probability at most C / N^(p/2). -/
theorem simultaneous_failure_bound (κ : ℝ) {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    (hA : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
    {B H : ℝ} (hB : 0 ≤ B) (hH : B < H)
    (p : ℕ) (hp : 0 < p) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ n,
      (runLaw M.toSamplerData n).real {ω | ∃ b ∈ Icc 0 B, hitSuccess S H b n ω = false} ≤
        C / Real.sqrt (population n)^p := by
  simp_rw [hit_failure_set S hB]
  exact hit_failure_bound S κ hc hcC hA hB hH p hp

end ParticleReview.AdaptiveRule
