module

public import ParticleShrinkingSqueeze
public import ParticleShrinkingTotal

/-! # A relative one-event bracket at the physical likelihood stop

Multiply the observed live remainder at the first strict hit by (1+δ)/δ.
This lies between the completed evidence and its geometric discount by
exactly one event. The estimate holds on every stream even at a tie.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M) {δ : ℝ}

theorem liveMean_likelihood_mono (n : ℕ) (ω : Noise M.toSamplerData n) :
    Monotone (fun k => S.liveMean n ω k M.likelihood) := by
  apply monotone_nat_of_le_succ
  intro k
  apply sub_nonneg.mp
  apply nonneg_of_mul_nonneg_right _ (show 0 < population n by unfold population; positivity)
  rw [S.population_mul_liveMean_succ_sub]
  exact sub_nonneg.mpr (not_lt.mp fun h =>
    (S.mass_birth_le_deleted n ω k).not_gt ((M.likelihood_lt_iff_mass_lt ..).mp h))

/-- The test at index zero fails as well, covering a hit on the first birth. -/
theorem stop_predecessor (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    δ * S.deadSum n ω (index S hδ n ω - 1) ≤ S.liveRemainder n ω (index S hδ n ω - 1) := by
  let j := index S hδ n ω - 1
  by_cases hj : j = 0
  · change δ * S.deadSum n ω j ≤ S.liveRemainder n ω j
    rw [hj, RefreshSchedule.deadSum, Finset.range_zero, Finset.sum_empty, mul_zero]
    exact (mul_pos (Real.exp_pos _) (liveMean_pos S n ω 0)).le
  by_contra! h
  have hk : index S hδ n ω ≤ j :=
    ((PositivePayoff.likelihood M).index_le_iff S hδ n ω j).mpr
      ⟨j, ⟨Nat.one_le_iff_ne_zero.mpr hj, le_rfl⟩, h⟩
  dsimp only [j] at hk hj
  omega

theorem stop_relative_bracket (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    let k := S.stopIndex n ω δ
    remainingWeight n 1 * S.total n ω k ≤ (1 + δ) * S.liveRemainder n ω k / δ ∧
      (1 + δ) * S.liveRemainder n ω k / δ < S.total n ω k := by
  rw [← PositivePayoff.likelihood_index S hδ]
  let k := index S hδ n ω
  let j := k - 1
  have hk : 1 ≤ k := ((PositivePayoff.likelihood M).index_spec S hδ n ω).1
  have hj : j + 1 = k := Nat.sub_add_cancel hk
  let L := S.liveMean n ω k M.likelihood
  have hp : δ * S.deadSum n ω j ≤ remainingWeight n j * L :=
    (stop_predecessor S hδ n ω).trans (mul_le_mul_of_nonneg_left
      (liveMean_likelihood_mono S n ω (Nat.sub_le k 1)) (Real.exp_nonneg _))
  have hstep : S.deadSum n ω k ≤ S.deadSum n ω j +
      (remainingWeight n j - remainingWeight n k) * L := by
    have hd := mul_le_mul_of_nonneg_left (deleted_le_liveMean S n ω (Nat.sub_le k 1))
      (eventWeight_succ_pos n j).le
    rw [RefreshSchedule.deadSum, RefreshSchedule.deadSum]
    conv_lhs => rw [← hj, Finset.sum_range_succ]
    apply add_le_add le_rfl
    exact hd.trans_eq (by rw [eventWeight,Nat.add_sub_cancel,hj])
  have hu : δ * S.total n ω k ≤ (1+δ) * (remainingWeight n j * L) := by
    change δ * (S.deadSum n ω k + remainingWeight n k * L) ≤ _
    linarith only [hp, mul_le_mul_of_nonneg_left hstep hδ.le]
  constructor
  · apply (le_div_iff₀ hδ).mpr
    change remainingWeight n 1 * S.total n ω k * δ ≤ (1+δ) * (remainingWeight n k * L)
    calc
      _ = remainingWeight n 1 * (δ * S.total n ω k) := by ring
      _ ≤ remainingWeight n 1 * ((1+δ) * (remainingWeight n j * L)) :=
        mul_le_mul_of_nonneg_left hu (Real.exp_nonneg _)
      _ = _ := by
        rw [show remainingWeight n 1 * ((1+δ) * (remainingWeight n j * L)) =
          (1+δ) * (remainingWeight n 1 * remainingWeight n j * L) by ring, ← weight_succ,hj]
  · apply (div_lt_iff₀ hδ).mpr
    have h : S.liveRemainder n ω k < δ * S.deadSum n ω k := hit_lt S hδ n ω
    change (1+δ) * S.liveRemainder n ω k < (S.deadSum n ω k + S.liveRemainder n ω k) * δ
    linarith only [h]

theorem stop_absolute_bracket (hδ : 0 < δ) (n : ℕ) (ω : Noise M.toSamplerData n) :
    let k := S.stopIndex n ω δ
    |(1 + δ) * S.liveRemainder n ω k / δ - S.total n ω k| ≤ 1 / population n := by
  let k := S.stopIndex n ω δ
  obtain ⟨hl,hu⟩ := stop_relative_bracket S hδ n ω
  have ht : S.total n ω k ≤ 1 := (le_abs_self _).trans
    (abs_gridTotal S (PositivePayoff.likelihood M).bounded n ω k)
  have he : 1 - remainingWeight n 1 ≤ 1 / population n := by
    simp only [remainingWeight, Nat.cast_one, population, neg_div]
    linarith only [Real.add_one_le_exp (-(1 / ((n : ℝ)+2)))]
  have hq : remainingWeight n 1 ≤ 1 :=
    Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg (by simp) (by positivity))
  dsimp only
  rw [abs_of_neg (sub_neg.mpr hu)]
  linarith only [hl,he,mul_le_of_le_one_right (sub_nonneg.mpr hq) ht]

end ParticleReview.Shrinking
