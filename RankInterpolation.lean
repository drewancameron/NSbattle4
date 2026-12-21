module

public import InnovationTimeMoment

/-! # Interpolating a record from its initial value and birth coordinates

Only finitely many birth values enter a fixed horizon. A fractional last cell
contributes its actual length, which vanishes at an integral grid endpoint. -/

@[expose] public section
noncomputable section
namespace NestedSampling

/-- Birth indices begin at one. The initial record value is already normalized. -/
def birthInterpolation (n : ℕ) (b : ℝ) (u : ℕ → ℝ) (t : ℝ) : ℝ :=
  let k := completed n t
  let θ := population n * t - k
  let v := b + (∑ j ∈ Finset.range k, u (j+1)) / population n
  if θ = 0 then v else v + θ * u (k+1) / population n

/-- A fixed finite sum of continuous cell weights represents the whole path. -/
theorem birthInterpolation_eq_sum (n : ℕ) (b : ℝ) (u : ℕ → ℝ)
    {H t : ℝ} (ht : t ∈ Set.Icc 0 H) :
    birthInterpolation n b u t =
      b + (∑ j ∈ Finset.range (completed n H + 1), cellPart n t j * u (j+1)) / population n := by
  have hk : completed n t < completed n H + 1 :=
    Nat.lt_succ_of_le (Nat.floor_mono (mul_le_mul_of_nonneg_left ht.2 (by unfold population; positivity)))
  rw [sum_cellPart n ht.1 hk (fun j => u (j+1))]
  simp only [birthInterpolation,add_div,add_assoc]
  split_ifs with he
  · rw [he,zero_mul,zero_div,add_zero]
  · rfl

/-- Continuity holds for any sequence of real birth values, without a common bound. -/
theorem continuous_birthInterpolation (n : ℕ) (b : ℝ) (u : ℕ → ℝ) {H : ℝ} (hH : 0 ≤ H) :
    Continuous (fun t : ClockInterval H => birthInterpolation n b u t) := by
  have hc : Continuous (fun t : ℝ =>
      b + (∑ j ∈ Finset.range (completed n H + 1), cellPart n t j * u (j+1)) / population n) := by
    unfold cellPart
    fun_prop
  have hp : ContinuousOn (birthInterpolation n b u) (Set.uIcc 0 H) :=
    hc.continuousOn.congr fun _ ht =>
      birthInterpolation_eq_sum n b u (Set.uIcc_of_le hH ▸ ht)
  rw [Set.uIcc_of_le hH] at hp
  exact continuousOn_iff_continuous_domRestrict.mp hp

end NestedSampling
