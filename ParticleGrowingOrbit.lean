module

public import ParticleGrowingDriftBound
public import ParticleGrowingSource
public import ParticleBatchGronwall

/-! # Propagation through arbitrary strict cuts and ordered walks

The time induction treats every word at once. Each use of the drift
adds one letter, so recursion terminates at fixed population and time
without a depth limit or a measurability assumption on a supremum.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling
namespace ParticleReview.Growing
open Batch (majorant majorant_eq_sum)
variable {d m n : ℕ} {M : Model d} (S : RefreshSchedule M)
variable {F : Fin m → Point d → ℝ} (hF : ∀ i, Measurable (F i))
    (hb : ∀ i x, |F i x| ≤ 1) (i₁ : Fin m) (h₁ : F i₁ = fun _ => 1)

include h₁ in
theorem strictCutError_le_of_words (k : Width n) (ω : Noise M k) (j l : ℕ)
    {R : ℝ} (hR : ∀ z : WordOrbitIndex m (l+1),
      |centeredRecord S k ω j (S.wordOrbitTest F z)| ≤ R) :
    strictCutError S k ω j ≤ R := by
  apply ciSup_le
  intro a
  let z : WordOrbitIndex m (l+1) := ⟨i₁,[.cut a],Nat.succ_le_succ (Nat.zero_le _)⟩
  simpa only [z, RefreshSchedule.wordOrbitTest, refreshWordTest, h₁] using hR z

include hF hb h₁ in
theorem word_drift_le (hrev : S.Reversible) (k : Width n) (hk : fraction k ≤ 1/2)
    (ω : Noise M k)
    {j l : ℕ} {H : ℝ} (hj : time k j ≤ H) {R : ℝ}
    (hR : ∀ w : WordOrbitIndex m (l+1), |centeredRecord S k ω j (S.wordOrbitTest F w)| ≤ R)
    (z : WordOrbitIndex m l) :
    |predictiveDrift S k ω j (S.wordOrbitTest F z)| ≤
      driftCoefficient H * R + 3 * scaledAtom S k H ω := by
  let q : Icc (0:ℝ) 1 := ⟨_,threshold_mem S k ω j⟩
  let w : WordOrbitIndex m (l+1) :=
    ⟨z.1,.inflow q :: z.2.val, Nat.succ_le_succ z.2.2⟩
  obtain ⟨hm,hb'⟩ := S.wordOrbitTest_properties hF hb z
  exact predictiveDrift_le S hrev k hk ω j hj hm hb' (hR w)
    (strictCutError_le_of_words S i₁ h₁ k ω j l hR)

include hF hb h₁ in
/-- G3.39 with the exact batch weights. A single finite-depth source
bound per depth and the scaled terminal atom dominate every choice of
cut parameters, including choices made after observing the run. -/
theorem word_record_le (hrev : S.Reversible) (k : Width n) (hk : fraction k ≤ 1/2)
    (ω : Noise M k)
    {H : ℝ} (Y : ℕ → Noise M k → ℝ)
    (hY : ∀ l (z : WordOrbitIndex m l) (j : ℕ), time k j ≤ H →
      |sourceNumerator S k (S.wordOrbitTest F z) j ω| / Real.sqrt (population n) ≤ Y l ω)
    (j : ℕ) (hj : time k j ≤ H) (l : ℕ) (z : WordOrbitIndex m l) :
    |centeredRecord S k ω j (S.wordOrbitTest F z)| ≤
      majorant (fraction k * driftCoefficient H)
        (fun b ξ => Y b ξ + 3 * H * scaledAtom S k H ξ) l j ω := by
  let C := driftCoefficient H
  let A := scaledAtom S k H ω
  let U := majorant (fraction k * C) (fun b ξ => Y b ξ + 3 * H * scaledAtom S k H ξ)
  induction j using Nat.strong_induction_on generalizing l with
  | h j ih =>
    have hD (i) (hi : i ∈ Finset.range j) :
        |predictiveDrift S k ω i (S.wordOrbitTest F z)| ≤ C * U (l+1) i ω + 3*A := by
      have hij := Finset.mem_range.mp hi
      have ht := (time_mono k hij.le).trans hj
      exact word_drift_le S hF hb i₁ h₁ hrev k hk ω ht (ih i hij ht (l+1)) z
    have ha : 0 ≤ A := scaledAtom_nonneg S k H ω
    have hA := mul_le_mul_of_nonneg_right ((sequential_le_time k j).trans hj) ha
    rw [centeredRecord_eq_source_add_drift, majorant_eq_sum]
    refine (abs_add_le ..).trans ?_
    rw [abs_div, abs_of_nonneg (Real.sqrt_nonneg _), abs_mul, abs_of_pos (fraction_pos k)]
    refine (add_le_add (hY l z j hj) (mul_le_mul_of_nonneg_left
      ((Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum hD)) (fraction_pos k).le)).trans ?_
    rw [Finset.sum_add_distrib, ← Finset.mul_sum, Finset.sum_const, Finset.card_range,
      nsmul_eq_mul]
    change Y l ω + fraction k * (C * (∑ i ∈ Finset.range j, U (l+1) i ω) + j*(3*A)) ≤
      Y l ω + 3 * H * A + fraction k * C * ∑ i ∈ Finset.range j, U (l+1) i ω
    linarith only [hA]

end ParticleReview.Growing
