module

public import ParticleAdaptiveCutoff
public import HigherSpacingMoments
import ParticleAdaptiveSurvivorBound
import SourceRateLimits

/-! # Revealed mass and the largest initial spacing on adaptive rows (G5.43)

The revealed mass starts at one. Each subsequent drop spans an open interval
free of initial masses. This is pathwise and makes no assumptions on the
selected covariances, on distinctness of particles or on positivity of cutoffs.
-/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Real Filter
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d : ℕ} {M : Model d} (S : AdaptiveRule M)

@[simp] theorem revealedMass_zero (n : ℕ) (ω : Noise M.toSamplerData n) :
    S.revealedMass n ω 0 = 1 := rfl

theorem measurable_revealedMass (n k : ℕ) :
    Measurable (fun ω => S.revealedMass n ω k) := by
  cases k with
  | zero => exact measurable_const
  | succ k =>
    simp_rw [S.revealedMass_succ]
    exact S.measurable_currentMass n k

theorem revealedMass_bounds (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.revealedMass n ω k ∈ Icc 0 1 := by
  cases k with
  | zero => simp
  | succ k =>
    rw [S.revealedMass_succ]
    exact S.currentMass_bounds n ω k

theorem antitone_revealedMass (n : ℕ) (ω : Noise M.toSamplerData n) :
    Antitone (S.revealedMass n ω) := by
  apply antitone_nat_of_succ_le
  rintro (_ | k)
  · exact (S.revealedMass_bounds n ω 1).2
  · rw [S.revealedMass_succ, S.revealedMass_succ]
    exact S.antitone_currentMass n ω (Nat.le_succ k)

/-- Exact one-event offset on the original time axis, including the first cell. -/
theorem revealedMass_completed_shift (n : ℕ) (ω : Noise M.toSamplerData n) (t : ℝ) :
    S.revealedMass n ω (completed n t) =
      if t < 1 / population n then 1
      else S.currentMass n ω (completed n (t - 1 / population n)) := by
  have hp : 0 < population n := by unfold population; positivity
  split
  · rename_i h
    rw [completed, Nat.floor_eq_zero.mpr (by rw [mul_comm]; exact (lt_div_iff₀ hp).mp h)]
    rfl
  · rename_i h
    have ht := mul_nonneg hp.le (sub_nonneg.mpr (le_of_not_gt h))
    have he : completed n t = completed n (t - 1 / population n) + 1 := by
      unfold completed
      rw [← Nat.floor_add_one ht, mul_sub, mul_one_div, div_self hp.ne', sub_add_cancel]
    rw [he, S.revealedMass_succ]

/-- An original label strictly below the last deletion has never been replaced. -/
theorem live_eq_initial_of_mass_lt_revealed (n : ℕ) (ω : Noise M.toSamplerData n)
    (k : ℕ) (i : Label n) (hi : M.mass (ω.1 i) < S.revealedMass n ω k) :
    S.live n ω k i = ω.1 i := by
  induction k with
  | zero => rfl
  | succ k ih =>
    have h := ih (hi.trans_le (S.antitone_revealedMass n ω (Nat.le_succ k)))
    have hne : i ≠ victim M.toSamplerData (S.live n ω k) (ω.2 k).1 := by
      intro he
      have heq : S.live n ω k i = S.deleted n ω (k+1) := by rw [he]; rfl
      rw [← h, heq] at hi
      exact (lt_irrefl _) hi
    simp only [live, Function.update_of_ne hne, h]

/-- The initial gap to one and every subsequent gap are controlled by the
same spacing maximum. Ties at either endpoint are allowed. -/
theorem revealed_sub_current_le_initialSpacing (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.revealedMass n ω k - S.currentMass n ω k ∈ Icc 0 (initialSpacing M n ω) := by
  have hle : S.currentMass n ω k ≤ S.revealedMass n ω k := by
    rw [← S.revealedMass_succ]
    exact S.antitone_revealedMass n ω (Nat.le_succ k)
  refine ⟨sub_nonneg.mpr hle, le_csSup ⟨1, ?_⟩
    ⟨_, _, (S.currentMass_bounds n ω k).1, (S.revealedMass_bounds n ω k).2, hle, ?_, rfl⟩⟩
  · rintro _ ⟨x, y, hx, hy, -, -, rfl⟩
    exact (sub_le_self y hx).trans hy
  · intro i hi
    have h := S.mass_live_le_currentMass n ω k i
    rw [S.live_eq_initial_of_mass_lt_revealed n ω k i hi.2] at h
    exact hi.1.not_ge h

def scaledCutoffOffsetSup (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) : ℝ :=
  ⨆ t : ClockInterval H, sqrt (population n) *
    |S.revealedMass n ω (completed n t) - S.currentMass n ω (completed n t)|

theorem scaledCutoffOffsetSup_nonneg (n : ℕ) (H : ℝ) (ω : Noise M.toSamplerData n) :
    0 ≤ S.scaledCutoffOffsetSup n H ω :=
  Real.iSup_nonneg fun _ => mul_nonneg (sqrt_nonneg _) (abs_nonneg _)

/-- The final partial cell uses precisely the last completed index.
At an integral terminal time this includes the terminal jump. -/
theorem scaledCutoffOffsetSup_eq_grid (n : ℕ) {H : ℝ} (hH : 0 ≤ H)
    (ω : Noise M.toSamplerData n) :
    S.scaledCutoffOffsetSup n H ω = ⨆ j : Fin (completed n H + 1),
      sqrt (population n) * |S.revealedMass n ω j - S.currentMass n ω j| := by
  let f (k : ℕ) := sqrt (population n) * |S.revealedMass n ω k - S.currentMass n ω k|
  have he : range (fun t : ClockInterval H => f (completed n t)) =
      range (fun j : Fin (completed n H + 1) => f j) := by
    ext x
    constructor
    · rintro ⟨t,rfl⟩
      have hN : 0 ≤ population n := by unfold population; positivity
      exact ⟨⟨_,Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left t.2.2 hN))⟩, rfl⟩
    · rintro ⟨j,rfl⟩
      exact ⟨⟨_,survivor_grid_mem hH (Nat.le_of_lt_succ j.2)⟩,congrArg f (completed_grid n j)⟩
  exact congrArg sSup he

theorem scaledCutoffOffset_le_sup (n : ℕ) (ω : Noise M.toSamplerData n)
    {H t : ℝ} (ht : t ∈ Icc 0 H) :
    sqrt (population n) * |S.revealedMass n ω (completed n t) - S.currentMass n ω (completed n t)| ≤
      S.scaledCutoffOffsetSup n H ω := by
  rw [S.scaledCutoffOffsetSup_eq_grid n (ht.1.trans ht.2)]
  have hj : completed n t ≤ completed n H :=
    Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity))
  exact le_ciSup (f := fun j : Fin (completed n H + 1) =>
    sqrt (population n) * |S.revealedMass n ω j - S.currentMass n ω j|)
    (finite_range _).bddAbove ⟨_,Nat.lt_succ_of_le hj⟩

theorem measurable_scaledCutoffOffsetSup (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    Measurable (S.scaledCutoffOffsetSup n H) := by
  rw [show S.scaledCutoffOffsetSup n H = _ from funext (S.scaledCutoffOffsetSup_eq_grid n hH)]
  simp_rw [← Real.norm_eq_abs]
  exact Measurable.iSup fun j : Fin (completed n H + 1) =>
    (((S.measurable_revealedMass n j).sub (S.measurable_currentMass n j)).norm).const_mul _

/-- G5.43 under the original row law, with the time supremum inside the norm. -/
theorem scaledCutoffOffsetSup_moment_order (n p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    MemLp (S.scaledCutoffOffsetSup n H) p (runLaw M.toSamplerData n) ∧
    lpNorm (S.scaledCutoffOffsetSup n H) p (runLaw M.toSamplerData n) ≤
      (log (population n + 1) + p) / sqrt (population n) := by
  have hN : 0 < population n := by unfold population; positivity
  have hs := sqrt_pos.mpr hN
  obtain ⟨hm,hb⟩ := initialSpacing_moment_order M n p hp
  have hu := hm.const_smul (sqrt (population n))
  have hdom (ω) : ‖S.scaledCutoffOffsetSup n H ω‖ ≤ (sqrt (population n) • initialSpacing M n) ω := by
    rw [Real.norm_of_nonneg (S.scaledCutoffOffsetSup_nonneg n H ω),
      S.scaledCutoffOffsetSup_eq_grid n hH]
    apply ciSup_le
    intro j
    have h := S.revealed_sub_current_le_initialSpacing n ω j
    rw [abs_of_nonneg h.1]
    exact mul_le_mul_of_nonneg_left h.2 hs.le
  refine ⟨hu.mono' (S.measurable_scaledCutoffOffsetSup n hH).aestronglyMeasurable
    (ae_of_all _ hdom), (lpNorm_mono_real hu hdom).trans ?_⟩
  rw [lpNorm_const_smul, coe_nnnorm, Real.norm_of_nonneg hs.le]
  apply (mul_le_mul_of_nonneg_left hb hs.le).trans_eq
  field_simp
  rw [sq_sqrt hN.le]

theorem tendsto_lpNorm_scaledCutoffOffsetSup (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    Tendsto (fun n => lpNorm (S.scaledCutoffOffsetSup n H) p (runLaw M.toSamplerData n))
      atTop (𝓝 0) := by
  refine squeeze_zero (fun _ => lpNorm_nonneg) (g := fun n => ((p:ℝ)+1) * sourceRho n)
    (fun n => (S.scaledCutoffOffsetSup_moment_order n p hp hH).2.trans ?_)
    (by simpa using tendsto_sourceRho.const_mul ((p:ℝ)+1))
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have h := Real.log_le_log (by positivity : 0 < population n + 1)
    (show population n + 1 ≤ population n * 2 by linarith)
  rw [Real.log_mul (by positivity) (by norm_num)] at h
  change _ ≤ ((p:ℝ)+1) * ((1+log (population n))^2 / sqrt (population n))
  rw [← mul_div_assoc]
  apply div_le_div_of_nonneg_right _ (sqrt_nonneg _)
  have h₁ := Real.log_nonneg hn
  have h₂ := Real.log_le_sub_one_of_pos (by norm_num : (0:ℝ) < 2)
  nlinarith only [h, h₁, h₂, mul_nonneg (Nat.cast_nonneg (α := ℝ) p) h₁,
    mul_nonneg (Nat.cast_nonneg (α := ℝ) p) (sq_nonneg (log (population n)))]

end ParticleReview.AdaptiveRule
