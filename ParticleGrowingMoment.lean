module

public import ParticleGrowingOrbit
public import ParticleGrowingWords
public import RefreshApplications

/-! # Uniform moments of records, thresholds and predictions

G3.39–44 and G4.18–23 for widths up to half the population.
At each positive integer order and for each specified leaf
family one Lᵖ majorant works at every grid index and all word
parameters in [0,1] through the stated depth. The constant is uniform over families
of that size and over eligible widths. No integral of an uncountable supremum is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
open scoped ENNReal
namespace ParticleReview.Growing
open Batch (majorant majorant_lpNorm majorant_nonneg majorant_mono)
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem ceil_fraction {n : ℕ} (k : Width n) {H : ℝ} (hH : 0 ≤ H) :
    fraction k * ⌈H / fraction k⌉₊ ≤ H+1 := by
  have hp := fraction_pos k
  have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (div_nonneg hH hp.le)).le hp.le
  rw [mul_add, mul_div_cancel₀ _ hp.ne', mul_one] at h
  exact h.trans (add_le_add_right (fraction_lt_one k).le _)

theorem wordRecord_bound [NeZero m] (hrev : S.Reversible)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ i₁, F i₁ = (fun _ => 1) →
      ∀ (l : ℕ) {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
        ∃ Z : Noise M k → ℝ, 0 ≤ Z ∧ MemLp Z p (runLaw M k) ∧
          lpNorm Z p (runLaw M k) ≤ B*((l:ℝ)+1)^2 ∧
          ∀ (ω : Noise M k) (j : ℕ), time k j ≤ H → ∀ z : WordOrbitIndex m l,
            |centeredRecord S k ω j (S.wordOrbitTest F z)| ≤ Z ω := by
  obtain ⟨B,hB,hY⟩ := wordSource_bound S (m := m) (S.invariant_moves hrev) p hp hH
  let K := historicalBinMomentBound M H p
  let C := driftCoefficient H
  have hC : 0 ≤ C := by unfold C driftCoefficient; positivity
  have hK : 0 ≤ K := by unfold K historicalBinMomentBound historyConcentrationConstant; positivity
  refine ⟨(B + 3*H*K)*exp (4*C*(H+1)), by positivity, ?_⟩
  intro F hF hb i₁ h₁ l n k hk
  choose Y hn hm hl hy using fun b => hY F hF hb b k hk
  let A := scaledAtom S k H
  let J := ⌈H / fraction k⌉₊
  have ha : MemLp A p (runLaw M k) :=
    (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev) k p hp hH hk).1
  have hAtom : lpNorm A p (runLaw M k) ≤ K :=
    lpNorm_scaled_historicalAtomMaximum_uniform_bins S (S.invariant_moves hrev) k p hp hH hk
  let U (b : ℕ) := Y b + (3*H) • A
  have hu (b : ℕ) (ω) : 0 ≤ U b ω :=
    add_nonneg (hn b ω) (mul_nonneg (by positivity) (scaledAtom_nonneg S k H ω))
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hU (b : ℕ) : MemLp (U b) p (runLaw M k) ∧
      lpNorm (U b) p (runLaw M k) ≤ (B + 3*H*K)*((b:ℝ)+1)^2 := by
    refine ⟨(hm b).add (ha.const_smul _), (lpNorm_add_le (hm b) hp').trans ?_⟩
    rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (by positivity : 0 ≤ 3*H), add_mul]
    refine add_le_add (hl b) ((mul_le_mul_of_nonneg_left hAtom (by positivity : 0 ≤ 3*H)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  have hc := mul_nonneg (fraction_pos k).le hC
  obtain ⟨hZ,hz⟩ := majorant_lpNorm hc hp' (by positivity) hU l J
  refine ⟨majorant (fraction k * C) U l J, majorant_nonneg hc hu l J, hZ, hz.trans ?_, ?_⟩
  · rw [mul_right_comm (_ + _) (exp _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (ceil_fraction k hH) hC
    dsimp [J]
    linarith only [h]
  · intro ω j hj z
    exact (word_record_le S hF hb i₁ h₁ hrev k hk ω Y
      (fun b w i hi => hy b ω w i (index_le_ceil k i hi)) j hj l z).trans
        (majorant_mono hc hu l ω (index_le_ceil k j hj))

/-- One bound controls the record through j and the cut and prediction
of batch j+1. It is uniform in the choice of a deterministic unit test.
The random majorant can depend on that test. -/
theorem fluctuations_bound (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
      ∀ {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∃ Z : Noise M k → ℝ, 0 ≤ Z ∧ MemLp Z p (runLaw M k) ∧ lpNorm Z p (runLaw M k) ≤ K ∧
        ∀ (ω : Noise M k) (j : ℕ), time k j ≤ H →
          |centeredRecord S k ω j f| ≤ Z ω ∧
          sqrt (population n) * |threshold S k ω j - r (time k (j+1))| ≤ Z ω ∧
          |predictiveDrift S k ω j f| ≤ Z ω := by
  obtain ⟨B,hB,h⟩ := wordRecord_bound S (m := 2) hrev p hp hH
  let K := historicalBinMomentBound M H p
  have hK : 0 ≤ K := by unfold K historicalBinMomentBound historyConcentrationConstant; positivity
  let C := driftCoefficient H
  have hC : 0 ≤ C := by unfold C driftCoefficient; positivity
  refine ⟨(1+C)*(B*4) + 3*K, by positivity, ?_⟩
  intro n k hk f hf hb
  let F : Fin 2 → Point d → ℝ := ![fun _ => 1, f]
  have hF : ∀ i, Measurable (F i) := by
    intro i; fin_cases i
    · exact measurable_const
    · exact hf
  have bF : ∀ i x, |F i x| ≤ 1 := by
    intro i; fin_cases i
    · simp [F]
    · exact hb
  obtain ⟨Y,hn,hm,hl,hy⟩ := h F hF bF 0 rfl 1 k hk
  norm_num at hl
  let A := scaledAtom S k H
  have ha : MemLp A p (runLaw M k) :=
    (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev) k p hp hH hk).1
  have hAtom : lpNorm A p (runLaw M k) ≤ K :=
    lpNorm_scaled_historicalAtomMaximum_uniform_bins S (S.invariant_moves hrev) k p hp hH hk
  have h₁ (ω) : 0 ≤ A ω := scaledAtom_nonneg S k H ω
  refine ⟨(1+C) • Y + (3:ℝ) • A, fun ω => add_nonneg (mul_nonneg (by positivity) (hn ω))
    (mul_nonneg (by norm_num) (h₁ ω)), (hm.const_smul _).add (ha.const_smul _), ?_, ?_⟩
  · apply (lpNorm_add_le (hm.const_smul _) (by exact_mod_cast hp)).trans
    rw [lpNorm_const_smul, lpNorm_const_smul, Real.nnnorm_of_nonneg (by positivity : 0 ≤ 1+C),
      Real.nnnorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
      (mul_le_mul_of_nonneg_left hAtom (by norm_num))
  · intro ω j hj
    have hY : Y ω ≤ (1+C)*Y ω + 3*A ω :=
      (le_mul_of_one_le_left (hn ω) (le_add_of_nonneg_right hC)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h₁ ω)))
    have hR := hy ω j hj
    have hc := strictCutError_le_of_words S (F := F) 0 rfl k ω j 0 hR
    let z : WordOrbitIndex 2 0 := ⟨1,[],le_rfl⟩
    refine ⟨(hR ⟨1,[],by simp⟩).trans hY,
      ((scaled_threshold_le S k ω j).trans hc).trans hY,
      (word_drift_le S hF bF 0 rfl hrev k hk ω hj hR z).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hn ω)) le_rfl

theorem predictiveDrift_bound (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ {n : ℕ} (k : Width n), fraction k ≤ 1/2 →
      ∀ j, time k j ≤ H → ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S k ω j f| ∂runLaw M k) ≤ C := by
  obtain ⟨C,hC,h⟩ := fluctuations_bound S hrev 1 (by decide) hH
  refine ⟨C,hC,?_⟩
  intro n k hk j hj f hf hb
  obtain ⟨Z,_,hm,hl,hZ⟩ := h k hk hf hb
  rw [Nat.cast_one] at hm hl
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hl
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hm.integrable le_rfl).norm (ae_of_all _ fun ω =>
      ((hZ ω j hj).2.2).trans (le_abs_self _))).trans hl

end ParticleReview.Growing
