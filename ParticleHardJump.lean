module

public import ParticleHardCut
public import ParticleGateRidge

/-! # The raw hard ellipsoid admits the whole rectangle at the crossing

This is a statement about the reference clock. Both coordinates of the
fit are the same band indicator. At zero trace the fallback admits each
point of a rectangle which was previously excluded. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set NestedSampling
namespace ParticleReview.Hard
open CurvedRidge

theorem target_pass_iff {s : ℝ} (hs : 0 ≤ s) {b : ℝ × ℝ} (hb : b ∈ ballTarget) :
    pass (ballClock s) (b - ballSeed) ↔ bandTime (1/8) ≤ s := by
  let u := ballSeed.1 - b.1
  let v := ballSeed.2 - b.2
  have hx : b.1 ∈ Ioo (1/4:ℝ) (3/8) := hb.1
  have hy : b.2 ∈ Ioo (1/8:ℝ) (3/16) := hb.2
  have hu : 1/2 ≤ u ∧ u ≤ 5/8 := by
    dsimp [u,ballSeed]
    constructor <;> linarith only [hx.1,hx.2]
  have hv : 1/2 ≤ v ∧ v ≤ 5/8 := by
    dsimp [v,ballSeed]
    constructor <;> linarith only [hy.1,hy.2]
  rw [← neg_sub ballSeed b,pass_neg,ballClock_eq hs]
  split_ifs with ht
  · refine iff_of_false (fun h => ?_) ht.not_ge
    have h' := h.2
    change 2 * ((1 + 1/2) * u^2 + (1 + 1/2) * v^2 + 2 * (1 - 1/2) * u * v) -
      (u^2 + v^2) < 1 at h'
    nlinarith only [h',hu.1,hv.1,sq_nonneg (u-1/2),sq_nonneg (v-1/2),
      mul_nonneg (sub_nonneg.mpr hu.1) (sub_nonneg.mpr hv.1)]
  · refine iff_of_true ⟨?_,?_⟩ (not_lt.mp ht)
    · change (-1 ≤ u ∧ -1 ≤ v) ∧ (u ≤ 1 ∧ v ≤ 1)
      constructor <;> constructor <;> linarith only [hu.1,hu.2,hv.1,hv.2]
    · change 2 * Gate.form Gate.identityShape u v - (u^2 + v^2) < 1
      rw [Gate.identityShape_form]
      linarith only [pow_le_pow_left₀ (by linarith only [hu.1] : 0 ≤ u) hu.2 2,
        pow_le_pow_left₀ (by linarith only [hv.1] : 0 ≤ v) hv.2 2]

private theorem seed_outside : ballSeed ∉ ballTarget := by norm_num [ballTarget,ballSeed]

private theorem target_measurable : MeasurableSet ballTarget :=
  measurableSet_Ioo.prod measurableSet_Ioo

/-- Every measurable subset receives its full prior mass at and after
the crossing, and zero before it. -/
theorem target_measure {s : ℝ} (hs : 0 ≤ s) {V : Set (ℝ × ℝ)}
    (hV : MeasurableSet V) (hsub : V ⊆ ballTarget) :
    move (ballClock s) ballSeed V = if s < bandTime (1/8) then 0 else prior V := by
  have hn : ballSeed ∉ V := fun ha => seed_outside (hsub ha)
  rw [move,Gate.kernel_apply_set _ _ _ _ hV,indicator_of_notMem hn,add_zero,Kernel.const_apply]
  have he : (∫⁻ b in V, ENNReal.ofReal (ellipsoid.prob (ballClock s) ballSeed b : ℝ) ∂prior) =
      ∫⁻ _ in V, (if bandTime (1/8) ≤ s then 1 else 0) ∂prior := by
    refine lintegral_congr_ae ?_
    filter_upwards [ae_restrict_mem hV] with b hb
    rw [prob_eq]
    simp only [target_pass_iff hs (hsub hb),apply_ite ENNReal.ofReal,ENNReal.ofReal_one,
      ENNReal.ofReal_zero]
  rw [he,setLIntegral_const]
  by_cases ht : s < bandTime (1/8)
  · simp only [ite_eq_left ht,ite_eq_right ht.not_ge,zero_mul]
  · simp only [ite_eq_right ht,ite_eq_left (not_lt.mp ht),one_mul]

theorem support_jump {s : ℝ} (hs : 0 ≤ s) :
    (s < bandTime (1/8) → move (ballClock s) ballSeed ballTarget = 0) ∧
    (bandTime (1/8) ≤ s → move (ballClock s) ballSeed ballTarget = ENNReal.ofReal (1/128)) := by
  rw [target_measure hs target_measurable (Subset.refl ballTarget),ballTarget_mass]
  exact ⟨fun ht => ite_eq_left ht,fun ht => ite_eq_right ht.not_gt⟩

/-- The same jump survives a strict destination rank test with a cutoff
at least as large as the rank mass of the band. -/
theorem support_jump_cut {s w : ℝ} (hs : 0 ≤ s) (hw : r (bandTime (1/8)) ≤ w) :
    (s < bandTime (1/8) → move (ballClock s) ballSeed
      (ballTarget ∩ {b | RandomRank.scoreRank prior score b < w}) = 0) ∧
    (bandTime (1/8) ≤ s → move (ballClock s) ballSeed
      (ballTarget ∩ {b | RandomRank.scoreRank prior score b < w}) = ENNReal.ofReal (1/128)) := by
  rw [move_cut_of_subset _ (by norm_num) hw target_measurable
    ball_inside_band.2 seed_outside]
  exact support_jump hs

end ParticleReview.Hard
