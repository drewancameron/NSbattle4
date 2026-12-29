module

public import ParticlePayoff
public import EvidenceProjection

/-! # Deterministic first-hit bounds for shrinking tolerances

A deleted likelihood is at most every later live likelihood. Applying
that comparison to the exact deletion widths gives a deterministic lower
bound on the time of the first strict hit. The preceding event supplies
the other side of the bracket, including when the hit is at event one. -/

@[expose] public section
noncomputable section
open Filter NestedSampling
open scoped Topology
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)
  {δ H : ℝ}

abbrev index (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℕ :=
  (PositivePayoff.likelihood M).index S hδ n ω

theorem liveMean_pos (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    0 < S.liveMean n ω k M.likelihood :=
  div_pos (Finset.sum_pos (fun _ _ => M.likelihood_pos _) Finset.univ_nonempty) (by positivity)

theorem liveMean_le_one (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    S.liveMean n ω k M.likelihood ≤ 1 :=
  (le_abs_self _).trans (abs_liveMean S (PositivePayoff.likelihood M).bounded n ω k)

theorem deleted_le_liveMean (n : ℕ) (ω : Noise M.toSamplerData n) {j k : ℕ} (hj : j ≤ k) :
    M.likelihood (S.deleted n ω (j+1)) ≤ S.liveMean n ω k M.likelihood := by
  have h (i : Label n) : M.likelihood (S.deleted n ω (j+1)) ≤
      M.likelihood (S.live n ω k i) := by
    rw [← not_lt, M.likelihood_lt_iff_mass_lt, S.mass_deleted_succ]
    exact ((S.mass_live_le_currentMass n ω k i).trans (S.antitone_currentMass n ω hj)).not_gt
  apply (le_div_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
  calc
    _ = ∑ _ : Label n, M.likelihood (S.deleted n ω (j+1)) := by simp [Label, mul_comm]
    _ ≤ _ := Finset.sum_le_sum fun i _ => h i

theorem dead_le (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    (PositivePayoff.likelihood M).dead S n ω k ≤
      (1 - remainingWeight n k) * S.liveMean n ω k M.likelihood := by
  rw [PositivePayoff.dead, ← sum_eventWeight, Finset.sum_mul]
  exact Finset.sum_le_sum fun j hj =>
    mul_le_mul_of_nonneg_left (deleted_le_liveMean S n ω (Finset.mem_range.mp hj).le)
      (eventWeight_succ_pos n j).le

theorem hit_lt (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    remainingWeight n (index S hδ n ω) * S.liveMean n ω (index S hδ n ω) M.likelihood <
      δ * (PositivePayoff.likelihood M).dead S n ω (index S hδ n ω) :=
  ((PositivePayoff.likelihood M).index_spec S hδ n ω).2

theorem prior_le (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    δ * (PositivePayoff.likelihood M).dead S n ω (index S hδ n ω - 1) ≤
      remainingWeight n (index S hδ n ω - 1) := by
  let j := index S hδ n ω - 1
  have hw : 0 < remainingWeight n j := Real.exp_pos _
  by_cases hj : j = 0
  · change δ * (PositivePayoff.likelihood M).dead S n ω j ≤ remainingWeight n j
    simpa only [PositivePayoff.dead, hj, Finset.range_zero, Finset.sum_empty, mul_zero] using
      (show 0 ≤ remainingWeight n 0 by rw [← hj]; exact hw.le)
  have hp : δ * (PositivePayoff.likelihood M).dead S n ω j ≤
      (PositivePayoff.likelihood M).live S n ω j := by
    by_contra! hlt
    have hk : index S hδ n ω ≤ j :=
      ((PositivePayoff.likelihood M).index_le_iff S hδ n ω j).mpr
        ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr hj, le_rfl⟩, hlt⟩
    dsimp only [j] at hk hj
    omega
  exact hp.trans (mul_le_of_le_one_right hw.le (liveMean_le_one S n ω j))

/-- Using the full width sum gives the strict bound δ/(1+δ). -/
theorem weight_lt (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    remainingWeight n (index S hδ n ω) < δ / (1 + δ) := by
  let k := index S hδ n ω
  have h := (hit_lt S hδ n ω).trans_le (mul_le_mul_of_nonneg_left (dead_le S n ω k) hδ.le)
  rw [← mul_assoc, mul_lt_mul_iff_left₀ (liveMean_pos S n ω k)] at h
  apply (lt_div_iff₀ (by positivity : 0 < 1 + δ)).mpr
  change remainingWeight n k * (1 + δ) < δ
  change remainingWeight n k < δ * (1 - remainingWeight n k) at h
  linarith

theorem weight_le (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    remainingWeight n (index S hδ n ω) ≤ δ :=
  (weight_lt S hδ n ω).le.trans (div_le_self hδ.le (by linarith))

theorem weight_succ (n k : ℕ) :
    remainingWeight n (k+1) = remainingWeight n 1 * remainingWeight n k := by
  rw [remainingWeight, remainingWeight, remainingWeight, ← Real.exp_add]
  push_cast
  congr 1
  ring

theorem ratio_bounds (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    remainingWeight n 1 * (PositivePayoff.likelihood M).dead S n ω (index S hδ n ω - 1) ≤
      remainingWeight n (index S hδ n ω) / δ ∧
    remainingWeight n (index S hδ n ω) / δ <
      (PositivePayoff.likelihood M).dead S n ω (index S hδ n ω) /
        S.liveMean n ω (index S hδ n ω) M.likelihood := by
  have hk : 1 ≤ index S hδ n ω := ((PositivePayoff.likelihood M).index_spec S hδ n ω).1
  constructor
  · apply (le_div_iff₀ hδ).mpr
    rw [mul_assoc, mul_comm _ δ]
    have hw : 0 < remainingWeight n 1 := Real.exp_pos _
    exact (mul_le_mul_of_nonneg_left (prior_le S hδ n ω) hw.le).trans_eq
      ((weight_succ n _).symm.trans (congrArg (remainingWeight n) (Nat.sub_add_cancel hk)))
  · rw [div_lt_div_iff₀ hδ (liveMean_pos S n ω _), mul_comm _ δ]
    exact hit_lt S hδ n ω

theorem completed_lt_index (hδ : 0 < δ) (hH : 0 ≤ H) (hd : δ < r H)
    (n : ℕ) (ω : Noise M.toSamplerData n) : completed n H < index S hδ n ω := by
  by_contra! h
  have hw : remainingWeight n (completed n H) ≤ remainingWeight n (index S hδ n ω) :=
    Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg (Nat.cast_le.mpr h)) (by positivity))
  exact hd.not_ge ((sub_nonneg.mp (remainingWeight_sub_r_bounds n hH).1).trans
    (hw.trans (weight_le S hδ n ω)))

theorem eventually_completed_lt_index {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (hH : 0 ≤ H) :
    ∀ᶠ n in atTop, ∀ ω, completed n H < index S (hδ n) n ω := by
  filter_upwards [hd.eventually (gt_mem_nhds (show 0 < r H from Real.exp_pos _))] with n hn
  exact completed_lt_index S (hδ n) hH hn n

end ParticleReview.Shrinking
