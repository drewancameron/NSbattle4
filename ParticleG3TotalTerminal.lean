module

public import ParticleG3TotalStep
public import ParticleG3Decrement
public import ParticleG3Error

/-! # G3. Terminal comparison for completed totals

Adding the historical tail to the observed score produces the deterministic
response path, up to the initial empirical centring and the accumulated
single-step discrepancies. The final fractional cell costs one mesh width
per historical occurrence. All three errors can be multiplied by another
family score from the same trajectory, even at a later time.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology NestedSampling
namespace ParticleReview
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {g : Point d → ℝ} {C t H : ℝ}

theorem totalScore_sub_path (hrev : S.Reversible) (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (n k : ℕ)
    (hk : k ≤ completed n t) (a : Label n) (ω : Noise M.toSamplerData n) :
    totalScore S n k a ω g - g3Path S (totalCurve S t g) (totalDecrement S t g) n k a ω =
      (fluidLiveMean M 0 g - S.liveMean n ω 0 g) +
      (∑ j ∈ Finset.range k, totalStepError S n j a ω g (fluidLiveMean M (familyGrid n (j+1)) g)) -
      familyRecord S n k a ω (totalTail S t g (familyGrid n k)) := by
  induction k with
  | zero =>
    rw [totalScore_zero, g3Path, g3Centered, familyRecord_zero,
      fluidLiveMean_totalCurve S hrev le_rfl ht hg bg]
    simp only [totalTail, familyGrid, Nat.cast_zero, zero_div, Finset.range_zero, Finset.sum_empty,
      r, neg_zero, Real.exp_zero]
    ring
  | succ k ih =>
    have hs := familyGrid_mem ht hk
    have hr : r (familyGrid n (k+1)) = remainingWeight n (k+1) := by
      rw [familyGrid,r,remainingWeight,population,neg_div]
    rw [g3Path_succ, Finset.sum_range_succ, familyRecord_succ, g3Birth, g3Centered,
      fluidLiveMean_totalCurve S hrev hs.1 hs.2 hg bg, totalDecrement, familyDecrement,
      totalStepError, show totalTail S t g (familyGrid n (k+1)) (S.birth n ω (k+1)) =
        totalCurve S t g (familyGrid n (k+1)) (S.birth n ω (k+1)) -
          r (familyGrid n (k+1)) * g (S.birth n ω (k+1)) from rfl, hr]
    linear_combination ih (Nat.le_of_succ_le hk)

private theorem terminal_tail_bound (ht : 0 ≤ t) (bg : ∀ x, |g x| ≤ C)
    (n : ℕ) (a : Label n) (ω : Noise M.toSamplerData n) :
    let k := completed n t
    |familyRecord S n k a ω (totalTail S t g (familyGrid n k))| ≤
      2*C * Real.exp (2*t) / population n * familyRecordCount S n k a ω := by
  intro k
  have hC := (abs_nonneg _).trans (bg 0)
  have hN : 0 < population n := by unfold population; positivity
  have hs := familyGrid_mem (n := n) ht (le_refl k)
  have hmesh : t - familyGrid n k ≤ 1 / population n := by
    rw [familyGrid,sub_div' hN.ne',div_le_div_iff_of_pos_right hN,mul_comm t]
    exact sub_le_iff_le_add'.mpr (Nat.lt_floor_add_one _).le
  apply familyRecord_bound
  intro x
  rw [totalTail_eq S hs.2]
  apply (norm_setIntegral_le_of_norm_le_const
    (f := fun v => totalIntegrand S g (familyGrid n k) v x)
    (s := Ioo (familyGrid n k) t) (μ := volume) (C := 2*C * Real.exp (2*t))
    (by simp [Real.volume_Ioo]) (fun _ hv =>
      abs_totalIntegrand_le S bg hs.1 (Ioo_subset_Icc_self hv) x)).trans
  rw [Real.volume_real_Ioo_of_le hs.2]
  exact (mul_le_mul_of_nonneg_left hmesh (by positivity : 0 ≤ 2*C * Real.exp (2*t))).trans_eq
    (mul_one_div ..)

private theorem terminal_diff_bound (hrev : S.Reversible) (ht : 0 ≤ t)
    (hg : Measurable g) (bg : ∀ x, |g x| ≤ C) (n : ℕ) (a : Label n)
    (ω : Noise M.toSamplerData n) :
    let k := completed n t
    let E := supError t (fun ω s => S.liveMean n ω (completed n s) g - fluidLiveMean M s g) ω
    |totalScore S n k a ω g - g3Path S (totalCurve S t g) (totalDecrement S t g) n k a ω| ≤
      ((5+2*t)*E + (4*C*(4+2*t) + 2*C*Real.exp (2*t)) / population n) *
        familyRecordCount S n k a ω := by
  intro k E
  have hE : 0 ≤ E := Real.iSup_nonneg fun _ => abs_nonneg _
  have h0 : |fluidLiveMean M 0 g - S.liveMean n ω 0 g| ≤ E := by
    rw [abs_sub_comm]
    simpa only [familyGrid, Nat.cast_zero, zero_div] using
      totalScore_live_error S hrev ht hg bg n ω (Nat.zero_le _)
  rw [totalScore_sub_path S hrev ht hg bg n k le_rfl]
  apply (abs_sub ..).trans
  apply (add_le_add_left (abs_add_le ..) _).trans
  apply (add_le_add (add_le_add
    (h0.trans (le_mul_of_one_le_right hE (familyRecordCount_bounds S n k a ω).1))
    (totalStepError_sum S hrev ht hg bg n a ω))
    (terminal_tail_bound S ht bg n a ω)).trans_eq
  unfold k E
  ring

/-- The weight may come from a later observation on the same run. -/
theorem total_terminal_small (hrev : S.Reversible) (ht : 0 ≤ t) (hg : Measurable g)
    (bg : ∀ x, |g x| ≤ C) (hH : t ≤ H)
    (W : ∀ n, Label n → Noise M.toSamplerData n → ℝ) (B : ℝ) (_hB : 0 ≤ B)
    (bW : ∀ n a ω, |W n a ω| ≤ B * familyRecordCount S n (completed n H) a ω) :
    FamilySmall M (fun n ω => (∑ a, W n a ω * (totalScore S n (completed n t) a ω g -
      g3Path S (totalCurve S t g) (totalDecrement S t g) n (completed n t) a ω)) /
        population n) := by
  let L := 4*C*(4+2*t) + 2*C*Real.exp (2*t)
  have hC := (abs_nonneg _).trans (bg 0)
  have hL : 0 ≤ L := by unfold L; positivity
  apply ((g3Small_liveMean S hrev ht hH hg bg (B*(5+2*t))).add
    (familySmall_mesh S (ht.trans hH) (B*L))).mono
  intro n ω
  let D a := familyRecordCount S n (completed n H) a ω
  let E := supError t (fun ω s => S.liveMean n ω (completed n s) g - fluidLiveMean M s g) ω
  let K := (5+2*t)*E + L / population n
  have hN : 0 < population n := by unfold population; positivity
  have hE : 0 ≤ E := Real.iSup_nonneg fun _ => abs_nonneg _
  have hK : 0 ≤ K := by unfold K; positivity
  have hk : completed n t ≤ completed n H := Nat.floor_mono (mul_le_mul_of_nonneg_left hH hN.le)
  have hb a : |W n a ω * (totalScore S n (completed n t) a ω g -
      g3Path S (totalCurve S t g) (totalDecrement S t g) n (completed n t) a ω)| ≤
        (B*K) * D a^2 := by
    rw [abs_mul]
    have hh := (terminal_diff_bound S hrev ht hg bg n a ω).trans
      (mul_le_mul_of_nonneg_left (familyRecordCount_mono S n a ω hk) hK)
    exact (mul_le_mul (bW n a ω) hh (abs_nonneg _) ((abs_nonneg _).trans (bW n a ω))).trans_eq
      (by unfold D; ring)
  rw [abs_div, abs_of_pos hN]
  apply (div_le_div_of_nonneg_right ((Finset.abs_sum_le_sum_abs ..).trans
    (Finset.sum_le_sum fun a _ => hb a)) hN.le).trans_eq
  rw [← Finset.mul_sum]
  change B*K * (∑ a, D a^2) / population n =
    B*(5+2*t)*E*((∑ a, D a^2)/population n) + B*L/population n*((∑ a, D a^2)/population n)
  unfold K
  ring

end ParticleReview
