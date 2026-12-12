module

public import QuadratureComparison

/-! # Completed-event evidence fluctuations and their live projection -/

@[expose] public section
noncomputable section
open Set

namespace NestedSampling
variable {d m l : ℕ}

theorem completed_grid (n k : ℕ) : completed n ((k : ℝ) / population n) = k := by
  have hN : 0 < population n := by unfold population; positivity
  unfold completed
  rw [show population n * ((k : ℝ) / population n) = k by field_simp, Nat.floor_natCast]

theorem polygon_grid {ι : Type*} (n k : ℕ) (H : ℝ) (w : ℝ → ι → ℝ) :
    polygon H (n+2) w ((k : ℝ) / population n) = w ((k : ℝ) / population n) := by
  have hgrid := completed_grid n k
  simp only [completed, population] at hgrid ⊢
  unfold polygon
  split
  · rfl
  · push_cast
    rw [hgrid]
    simp

theorem remainingWeight_sub_r_bounds (n : ℕ) {t : ℝ} (ht : 0 ≤ t) :
    remainingWeight n (completed n t) - r t ∈ Icc 0 (1 / population n) := by
  let a := (completed n t : ℝ) / population n
  have hN : 0 < population n := by unfold population; positivity
  have ha : 0 ≤ a := div_nonneg (Nat.cast_nonneg _) hN.le
  have hat : a ≤ t := (div_le_iff₀ hN).mpr (by
    simpa [completed, mul_comm] using Nat.floor_le (mul_nonneg hN.le ht))
  have hmesh : t - a ≤ 1 / population n := by
    dsimp [a]
    rw [sub_div' hN.ne', div_le_div_iff_of_pos_right hN, completed, mul_comm t]
    linarith [Nat.lt_floor_add_one (population n * t)]
  have hw : remainingWeight n (completed n t) = Real.exp (-a) := by simp [remainingWeight, a, population, neg_div]
  rw [hw]
  change Real.exp (-a) - Real.exp (-t) ∈ Icc 0 _
  refine ⟨sub_nonneg.mpr (Real.exp_le_exp.mpr (neg_le_neg hat)), ?_⟩
  have hid : Real.exp (-t) = Real.exp (-a) * Real.exp (-(t - a)) := by
    rw [← Real.exp_add]; ring_nf
  rw [hid, ← mul_one_sub]
  calc
    _ ≤ 1 - Real.exp (-(t-a)) := mul_le_of_le_one_left
      (sub_nonneg.mpr (Real.exp_le_one_iff.mpr (by linarith)))
      (Real.exp_le_one_iff.mpr (neg_nonpos.mpr ha))
    _ ≤ t - a := by linarith [Real.one_sub_le_exp_neg (t-a)]
    _ ≤ _ := hmesh

private theorem liveMean_likelihood_bounds (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    liveMean M.toSamplerData n ω k M.likelihood ∈ Icc 0 1 := by
  constructor
  · exact div_nonneg (Finset.sum_nonneg fun _ _ => (M.likelihood_pos _).le) (by positivity)
  · apply (div_le_iff₀ (by positivity : 0 < (n+2 : ℝ))).mpr
    calc
      _ ≤ ∑ _ : Label n, (1 : ℝ) := Finset.sum_le_sum fun i _ => M.likelihood_le_one _
      _ = _ := by simp [Label]

/-- On the original row the projection error is the mesh weight error times the
actual post-replacement mean likelihood. -/
theorem remainder_projection_error (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    withEvidence M F n ω t (.inr .remainder) - r t * fluctuation M F n ω t (.live F.likelihoodIndex) =
      Real.sqrt (population n) * (remainingWeight n (completed n t) - r t) *
        liveMean M.toSamplerData n ω (completed n t) M.likelihood := by
  simp only [withEvidence, fluctuation, centre, observation, F.likelihood_eq, liveRemainder,
    fluidLiveMean, remainderCentre, show M.toSamplerData.likelihood = M.likelihood by rfl]
  field_simp [show r t ≠ 0 from (Real.exp_pos _).ne']
  ring

theorem remainder_projection_bounds (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    withEvidence M F n ω t (.inr .remainder) - r t * fluctuation M F n ω t (.live F.likelihoodIndex) ∈
      Icc 0 (1 / Real.sqrt (population n)) := by
  rw [remainder_projection_error]
  obtain ⟨hw, hle⟩ := remainingWeight_sub_r_bounds n ht
  obtain ⟨hm, hm1⟩ := liveMean_likelihood_bounds M n ω (completed n t)
  have hN : 0 < population n := by unfold population; positivity
  have hpos := mul_nonneg (Real.sqrt_nonneg (population n)) hw
  exact ⟨mul_nonneg hpos hm, calc
    _ ≤ _ := mul_le_of_le_one_right hpos hm1
    _ ≤ Real.sqrt (population n) * (1 / population n) := by gcongr
    _ = _ := by field_simp; exact Real.sq_sqrt hN.le⟩

/-- The completed total splits exactly into its dead and live fluctuations. -/
theorem dead_fluctuation_eq_total_sub_remainder (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) (t : ℝ) :
    withEvidence M F n ω t (.inr .dead) =
      fluctuation M F n ω t .evidence - withEvidence M F n ω t (.inr .remainder) := by
  simp only [withEvidence, fluctuation, observation, centre, total, ← deadCentre_add_remainderCentre M t]
  ring

/-- The dead fluctuation lies below its projection by the mesh error of the live remainder. -/
theorem dead_projection_bounds (M : Model d) (F : Tests M m l) (n : ℕ)
    (ω : Noise M.toSamplerData n) {t : ℝ} (ht : 0 ≤ t) :
    (fluctuation M F n ω t .evidence - r t * fluctuation M F n ω t (.live F.likelihoodIndex)) -
      withEvidence M F n ω t (.inr .dead) ∈ Icc 0 (1 / Real.sqrt (population n)) := by
  rw [dead_fluctuation_eq_total_sub_remainder, sub_sub_sub_cancel_left]
  exact remainder_projection_bounds M F n ω ht

end NestedSampling
