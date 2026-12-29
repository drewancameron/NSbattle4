module

public import ParticleShrinkingFamilyMoment

/-! # Discounted second moments averaged over founders

The exact sum of all record counts is N+k. Split the second moment
between this first moment and the rising-factorial third moment. This
gives a growth exponent strictly below two on every sufficiently large
row, uniformly even in the event count. -/

@[expose] public section
noncomputable section
open MeasureTheory Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem split_sq {x t : ℝ} (hx : 0 ≤ x) (ht : 0 < t) :
    x^2 ≤ t * x + x^3 / t := by
  rcases le_total x t with h | h
  · rw [sq]
    exact (mul_le_mul_of_nonneg_right h hx).trans (le_add_of_nonneg_right (by positivity))
  · apply le_add_of_nonneg_of_le (by positivity)
    rw [le_div_iff₀ ht,pow_succ]
    exact mul_le_mul_of_nonneg_left h (sq_nonneg _)

private theorem third_bound {n : ℕ} (hn : 15 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    (∫ ω, (∑ a, familyRecordCount S n k a ω ^ 3) / population n
      ∂runLaw M.toSamplerData n) ≤ 6 * exp (13/4*t) := by
  intro k
  have hN : 0 < population n := by unfold population; positivity
  have hk : (k:ℝ) ≤ population n * t := Nat.floor_le (mul_nonneg hN.le ht)
  have hu : (k:ℝ)*3/(n+1:ℝ) ≤ 13/4*t := by
    rw [div_le_iff₀ (by positivity)]
    have hn' : (15:ℝ) ≤ n := by exact_mod_cast hn
    unfold population at hk
    linarith only [ht,hk,mul_le_mul_of_nonneg_right hn' ht]
  have hi (a : Label n) (_ : a ∈ Finset.univ) := integrable_familyRecordCount_pow S n k a 3
  rw [integral_div,integral_finsetSum _ hi,div_le_iff₀ hN]
  apply (Finset.sum_le_sum (s := Finset.univ) (fun a _ => family_moment S n k a 3)).trans
  rw [Finset.sum_const,nsmul_eq_mul,
    show ((Finset.univ : Finset (Label n)).card:ℝ) = population n by simp [Label,population],
    mul_comm (6 * _)]
  apply mul_le_mul_of_nonneg_left _ hN.le
  norm_num [Nat.factorial]
  exact hu

/-- All founders, extinct or live, with the normalized sum inside the expectation. -/
theorem family_second_discount {n : ℕ} (hn : 15 ≤ n) {t : ℝ} (ht : 0 ≤ t) :
    let k := completed n t
    (∫ ω, (∑ a, familyRecordCount S n k a ω ^ 2) / population n
      ∂runLaw M.toSamplerData n) ≤ 14 * exp (7/4*t) := by
  intro k
  let D := exp (13/8*t)
  have hd : 0 < D := exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hk : (k:ℝ) ≤ population n * t := Nat.floor_le (mul_nonneg hN.le ht)
  have hfirst : (population n + k) / population n ≤ 8 * exp (t/8) := by
    rw [div_le_iff₀ hN]
    linarith only [hN,hk,mul_le_mul_of_nonneg_right (add_one_le_exp (t/8)) hN.le]
  let X (p : ℕ) (ω : Noise M.toSamplerData n) :=
    (∑ a, familyRecordCount S n k a ω ^ p) / population n
  have hX (p) : Integrable (X p) (runLaw M.toSamplerData n) :=
    (familyRecordCount_average_moments S ht p n).1
  have hpoint (ω) : X 2 ω ≤ D * (8 * exp (t/8)) + X 3 ω / D := by
    have hsplit (a : Label n) (_ : a ∈ Finset.univ) :=
      split_sq (zero_le_one.trans (familyRecordCount_bounds S n k a ω).1) hd
    apply (div_le_div_of_nonneg_right (Finset.sum_le_sum hsplit) hN.le).trans
    rw [Finset.sum_add_distrib,← Finset.mul_sum,sum_familyRecordCount,← Finset.sum_div,
      add_div,mul_div_assoc,div_right_comm _ D]
    exact add_le_add (mul_le_mul_of_nonneg_left hfirst hd.le) le_rfl
  apply (integral_mono (hX 2) ((integrable_const _).add ((hX 3).div_const D)) hpoint).trans
  simp only [Pi.add_apply]
  rw [integral_add (integrable_const _) ((hX 3).div_const D), integral_const,probReal_univ,
    one_smul,integral_div]
  apply (add_le_add le_rfl (div_le_div_of_nonneg_right (third_bound S hn ht) hd.le)).trans
  have h1 : D * (8 * exp (t/8)) = 8 * exp (7/4*t) := by
    unfold D
    rw [mul_left_comm,← exp_add]
    ring_nf
  have h2 : 6 * exp (13/4*t) / D ≤ 6 * exp (7/4*t) := by
    unfold D
    rw [mul_div_assoc,← exp_sub]
    exact mul_le_mul_of_nonneg_left (exp_le_exp.mpr (by linarith)) (by norm_num)
  rw [h1]
  linarith only [h2]

end ParticleReview.Shrinking
