module

public import ParticleBatchDriftBound
public import ParticleBatchGronwall

/-! # Propagation through arbitrary strict cuts and ordered walks

The time induction treats every word at once. Each use of the drift
adds one letter, so recursion terminates at fixed population and time
without a depth limit or a measurability assumption on a supremum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Batch
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)
variable {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1)

include h₁ in
theorem strictCutError_le_of_words (n : ℕ) (ω : Noise M n) (j k : ℕ)
    {R : ℝ} (hR : ∀ z : WordOrbitIndex m (k+1),
      |centeredRecord S n ω j (S.wordOrbitTest F z)| ≤ R) :
    strictCutError S n ω j ≤ R := by
  apply ciSup_le
  intro a
  let z : WordOrbitIndex m (k+1) := ⟨i₁,[.cut a],Nat.succ_le_succ (Nat.zero_le _)⟩
  simpa only [z, RefreshSchedule.wordOrbitTest, refreshWordTest, h₁] using hR z

include hF hb h₁ in
theorem word_drift_le (hrev : S.Reversible) (n : ℕ) (ω : Noise M n)
    {j k : ℕ} {H : ℝ} (hj : time n j ≤ H) {R : ℝ}
    (hR : ∀ w : WordOrbitIndex m (k+1), |centeredRecord S n ω j (S.wordOrbitTest F w)| ≤ R)
    (z : WordOrbitIndex m k) :
    |predictiveDrift S n ω j (S.wordOrbitTest F z)| ≤
      driftCoefficient H * R + 3 * scaledAtom S n H ω := by
  let q : Icc (0:ℝ) 1 := ⟨_,threshold_mem S n ω j⟩
  let w : WordOrbitIndex m (k+1) :=
    ⟨z.1,.inflow q :: z.2.val, Nat.succ_le_succ z.2.2⟩
  obtain ⟨hm,hb'⟩ := S.wordOrbitTest_properties hF hb z
  exact predictiveDrift_le S hrev n ω j hj hm hb' (hR w)
    (strictCutError_le_of_words S i₁ h₁ n ω j k hR)

theorem time_mono (n : ℕ) : Monotone (time n) :=
  fun _ _ hij => mul_le_mul_of_nonneg_right (Nat.cast_le.mpr hij) (step_pos n).le

include hF hb h₁ in
/-- G3.39 with the exact batch weights. A single finite-depth source
bound per depth and the scaled terminal atom dominate every choice of
cut parameters, including choices made after observing the run. -/
theorem word_record_le (hrev : S.Reversible) (n : ℕ) (ω : Noise M n)
    {H : ℝ} (Y : ℕ → Noise M n → ℝ)
    (hY : ∀ k (z : WordOrbitIndex m k) (j : ℕ), time n j ≤ H →
      |sourceNumerator S n (S.wordOrbitTest F z) j ω| / Real.sqrt (population (n+1)) ≤ Y k ω)
    (j : ℕ) (hj : time n j ≤ H) (k : ℕ) (z : WordOrbitIndex m k) :
    |centeredRecord S n ω j (S.wordOrbitTest F z)| ≤
      majorant (fraction n * driftCoefficient H)
        (fun l ξ => Y l ξ + 3 * H * scaledAtom S n H ξ) k j ω := by
  let C := driftCoefficient H
  let A := scaledAtom S n H ω
  let U := majorant (fraction n * C) (fun l ξ => Y l ξ + 3 * H * scaledAtom S n H ξ)
  induction j using Nat.strong_induction_on generalizing k with
  | h j ih =>
    have hD (i) (hi : i ∈ Finset.range j) :
        |predictiveDrift S n ω i (S.wordOrbitTest F z)| ≤ C * U (k+1) i ω + 3*A := by
      have hij := Finset.mem_range.mp hi
      have ht := (time_mono n hij.le).trans hj
      exact word_drift_le S hF hb i₁ h₁ hrev n ω ht (ih i hij ht (k+1)) z
    have ha : 0 ≤ A := scaledAtom_nonneg S n H ω
    have hA := mul_le_mul_of_nonneg_right ((sequential_le_time n j).trans hj) ha
    rw [centeredRecord_eq_source_add_drift, majorant_eq_sum]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos (fraction_pos n)]
    refine (add_le_add (hY k z j hj) (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hD)) (fraction_pos n).le)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    change Y k ω + fraction n * (C * (∑ i ∈ Finset.range j, U (k+1) i ω) + j*(3*A)) ≤
      Y k ω + 3 * H * A + fraction n * C * ∑ i ∈ Finset.range j, U (k+1) i ω
    linarith only [hA]

end ParticleReview.Batch
