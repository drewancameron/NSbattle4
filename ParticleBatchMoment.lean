module

public import ParticleBatchOrbit
public import ParticleBatchWords
public import RefreshApplications

/-! # Uniform moments of records, thresholds and predictions

The batch versions of G3.39–44 and G4.18–21. For each specified leaf
family one Lᵖ majorant works at every grid index and all word
parameters in [0,1] through the stated depth. The constant is uniform over families
of that size. No integral of an uncountable supremum is required.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set NestedSampling Real
open scoped ENNReal
namespace ParticleReview.Batch
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem ceil_fraction (n : ℕ) {H : ℝ} (hH : 0 ≤ H) :
    fraction n * ⌈population (n+1)*H⌉₊ ≤ 2*H+1 := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  have h := mul_le_mul_of_nonneg_left (Nat.ceil_lt_add_one (mul_nonneg hN.le hH)).le
    (fraction_pos n).le
  have he : fraction n * (population (n+1)*H + 1) = 2*H + fraction n := by
    unfold fraction
    field_simp
  exact h.trans (he.trans_le (add_le_add_right (fraction_lt_one n).le _))

theorem wordRecord_bound [NeZero m] (hrev : S.Reversible)
    (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ B : ℝ, 0 ≤ B ∧ ∀ (F : Fin m → Point d → ℝ), (∀ i, Measurable (F i)) →
      (∀ i x, |F i x| ≤ 1) → ∀ i₁, F i₁ = (fun _ => 1) → ∀ k n : ℕ,
        ∃ Z : Noise M n → ℝ, 0 ≤ Z ∧ MemLp Z p (runLaw M n) ∧
          lpNorm Z p (runLaw M n) ≤ B*((k:ℝ)+1)^2 ∧
          ∀ (ω : Noise M n) (j : ℕ), time n j ≤ H → ∀ z : WordOrbitIndex m k,
            |centeredRecord S n ω j (S.wordOrbitTest F z)| ≤ Z ω := by
  obtain ⟨B,hB,hY⟩ := wordSource_bound S (m := m) (S.invariant_moves hrev) p hp hH
  let K := historicalBinMomentBound M (6*(H+1)) p
  let C := driftCoefficient H
  have hC : 0 ≤ C := by unfold C driftCoefficient; positivity
  have hK : 0 ≤ K := by unfold K historicalBinMomentBound historyConcentrationConstant; positivity
  refine ⟨(B + 3*H*K)*exp (4*C*(2*H+1)), by positivity, ?_⟩
  intro F hF hb i₁ h₁ k n
  choose Y hn hm hl hy using fun l => hY F hF hb l n
  let A := scaledAtom S n H
  let J := ⌈population (n+1)*H⌉₊
  have ha : MemLp A p (runLaw M n) :=
    (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev) n p hp hH).1
  have hk : lpNorm A p (runLaw M n) ≤ K :=
    lpNorm_scaled_historicalAtomMaximum_uniform_bins S (S.invariant_moves hrev) n p hp hH
  let U (l : ℕ) := Y l + (3*H) • A
  have hu (l : ℕ) (ω) : 0 ≤ U l ω :=
    add_nonneg (hn l ω) (mul_nonneg (by positivity) (scaledAtom_nonneg S n H ω))
  have hp' : 1 ≤ (p : ℝ≥0∞) := by exact_mod_cast hp
  have hU (l : ℕ) : MemLp (U l) p (runLaw M n) ∧
      lpNorm (U l) p (runLaw M n) ≤ (B + 3*H*K)*((l:ℝ)+1)^2 := by
    refine ⟨(hm l).add (ha.const_smul _), (lpNorm_add_le (hm l) hp').trans ?_⟩
    rw [lpNorm_const_smul, Real.nnnorm_of_nonneg (by positivity : 0 ≤ 3*H), add_mul]
    refine add_le_add (hl l) ((mul_le_mul_of_nonneg_left hk (by positivity : 0 ≤ 3*H)).trans ?_)
    exact le_mul_of_one_le_right (by positivity) (one_le_pow₀ (by simp))
  have hc := mul_nonneg (fraction_pos n).le hC
  obtain ⟨hZ,hz⟩ := majorant_lpNorm hc hp' (by positivity) hU k J
  refine ⟨majorant (fraction n * C) U k J, majorant_nonneg hc hu k J, hZ, hz.trans ?_, ?_⟩
  · rw [mul_right_comm (_ + _) (exp _)]
    apply mul_le_mul_of_nonneg_left _ (by positivity)
    apply exp_le_exp.mpr
    have h := mul_le_mul_of_nonneg_left (ceil_fraction n hH) hC
    dsimp [J]
    linarith only [h]
  · intro ω j hj z
    exact (word_record_le S hF hb i₁ h₁ hrev n ω Y
      (fun l w i hi => hy l ω w i (index_le_ceil n i hi)) j hj k z).trans
        (majorant_mono hc hu k ω (index_le_ceil n j hj))

/-- One bound controls the record through j and the cut and prediction
of batch j+1. It is uniform in the choice of a deterministic unit test.
The random majorant can depend on that test. -/
theorem fluctuations_bound (hrev : S.Reversible) (p : ℕ) (hp : 0 < p) {H : ℝ} (hH : 0 ≤ H) :
    ∃ K : ℝ, 0 ≤ K ∧ ∀ (n : ℕ) {f : Point d → ℝ}, Measurable f → (∀ x, |f x| ≤ 1) →
      ∃ Z : Noise M n → ℝ, 0 ≤ Z ∧ MemLp Z p (runLaw M n) ∧ lpNorm Z p (runLaw M n) ≤ K ∧
        ∀ (ω : Noise M n) (j : ℕ), time n j ≤ H →
          |centeredRecord S n ω j f| ≤ Z ω ∧
          sqrt (population (n+1)) * |threshold S n ω j - r (time n (j+1))| ≤ Z ω ∧
          |predictiveDrift S n ω j f| ≤ Z ω := by
  obtain ⟨B,hB,h⟩ := wordRecord_bound S (m := 2) hrev p hp hH
  let K := historicalBinMomentBound M (6*(H+1)) p
  have hK : 0 ≤ K := by unfold K historicalBinMomentBound historyConcentrationConstant; positivity
  let C := driftCoefficient H
  have hC : 0 ≤ C := by unfold C driftCoefficient; positivity
  refine ⟨(1+C)*(B*4) + 3*K, by positivity, ?_⟩
  intro n f hf hb
  let F : Fin 2 → Point d → ℝ := ![fun _ => 1, f]
  have hF : ∀ i, Measurable (F i) := by
    intro i; fin_cases i
    · exact measurable_const
    · exact hf
  have bF : ∀ i x, |F i x| ≤ 1 := by
    intro i; fin_cases i
    · simp [F]
    · exact hb
  obtain ⟨Y,hn,hm,hl,hy⟩ := h F hF bF 0 rfl 1 n
  norm_num at hl
  let A := scaledAtom S n H
  have ha : MemLp A p (runLaw M n) :=
    (lpNorm_scaled_historicalAtomMaximum_le_bins S (S.invariant_moves hrev) n p hp hH).1
  have hk : lpNorm A p (runLaw M n) ≤ K :=
    lpNorm_scaled_historicalAtomMaximum_uniform_bins S (S.invariant_moves hrev) n p hp hH
  have h₁ (ω) : 0 ≤ A ω := scaledAtom_nonneg S n H ω
  refine ⟨(1+C) • Y + (3:ℝ) • A, fun ω => add_nonneg (mul_nonneg (by positivity) (hn ω))
    (mul_nonneg (by norm_num) (h₁ ω)), (hm.const_smul _).add (ha.const_smul _), ?_, ?_⟩
  · apply (lpNorm_add_le (hm.const_smul _) (by exact_mod_cast hp)).trans
    rw [lpNorm_const_smul, lpNorm_const_smul, Real.nnnorm_of_nonneg (by positivity : 0 ≤ 1+C),
      Real.nnnorm_of_nonneg (by norm_num : (0:ℝ) ≤ 3)]
    exact add_le_add (mul_le_mul_of_nonneg_left hl (by positivity))
      (mul_le_mul_of_nonneg_left hk (by norm_num))
  · intro ω j hj
    have hY : Y ω ≤ (1+C)*Y ω + 3*A ω :=
      (le_mul_of_one_le_left (hn ω) (le_add_of_nonneg_right hC)).trans
        (le_add_of_nonneg_right (mul_nonneg (by norm_num) (h₁ ω)))
    have hR := hy ω j hj
    have hc := strictCutError_le_of_words S (F := F) 0 rfl n ω j 0 hR
    let z : WordOrbitIndex 2 0 := ⟨1,[],le_rfl⟩
    refine ⟨(hR ⟨1,[],by simp⟩).trans hY,
      ((scaled_threshold_le S n ω j).trans hc).trans hY,
      (word_drift_le S hF bF 0 rfl hrev n ω hj hR z).trans ?_⟩
    exact add_le_add (mul_le_mul_of_nonneg_right (le_add_of_nonneg_left zero_le_one) (hn ω)) le_rfl

theorem predictiveDrift_bound (hrev : S.Reversible) {H : ℝ} (hH : 0 ≤ H) :
    ∃ C : ℝ, 0 ≤ C ∧ ∀ (n j : ℕ), time n j ≤ H → ∀ {f : Point d → ℝ},
      Measurable f → (∀ x, |f x| ≤ 1) →
      (∫ ω, |predictiveDrift S n ω j f| ∂runLaw M n) ≤ C := by
  obtain ⟨C,hC,h⟩ := fluctuations_bound S hrev 1 (by decide) hH
  refine ⟨C,hC,?_⟩
  intro n j hj f hf hb
  obtain ⟨Z,_,hm,hl,hZ⟩ := h n hf hb
  rw [Nat.cast_one] at hm hl
  rw [lpNorm_one_eq_integral_norm hm.aestronglyMeasurable] at hl
  exact (integral_mono_of_nonneg (ae_of_all _ fun _ => abs_nonneg _)
    (hm.integrable le_rfl).norm (ae_of_all _ fun ω =>
      ((hZ ω j hj).2.2).trans (le_abs_self _))).trans hl

end ParticleReview.Batch
