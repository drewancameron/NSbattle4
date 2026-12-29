module

public import ParticleWideInflowSource

/-! # The endpoint inflow comparison at small times

Use G3.39–44 at depth two for the integrated drift of each
depth-one inflow. The same bound controls the random choice of the
next cut. A large threshold error costs a quadratic term divided
by the localization radius in root-population units. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Real NestedSampling
namespace ParticleReview.Growing.Wide
variable {d n : ℕ} {M : Model d} (S : RefreshSchedule M)

/-- One depth-two envelope X controls the two records, the diagnostic
for localization, and the drift accumulated up to the observation. -/
theorem inflow_bound (hrev : S.Reversible)
    {F : Fin 2 → Point d → ℝ} (hF : ∀ i, Measurable (F i)) (bF : ∀ i x, |F i x| ≤ 1)
    (h₁ : F 0 = fun _ => 1) (k : Width n) (hk : fraction k ≤ 1/2) (ω : Noise M k)
    (j : ℕ) (hj : time k j ≤ 1) {X Z R : ℝ} (hx : 0 ≤ X) (hz : 0 ≤ Z) (hR : 0 < R)
    (hX : ∀ i, time k i ≤ 1 → ∀ z : WordOrbitIndex 2 2,
      |centeredRecord S k ω i (S.wordOrbitTest F z)| ≤ X)
    (hZ : ∀ a b : Icc (0:ℝ) 1, |a.val - b.val| < R / sqrt (population n) →
      let Y u := sourceNumerator S k (S.wordOrbitTest F (inflowWord u)) j ω / sqrt (population n)
      |Y a - Y b| ≤ 2 * Z) :
    let Y u := centeredRecord S k ω j (cutTest M u (refreshProduct M S.moves u (F 1)))
    |Y (threshold S k ω j) - Y (r (time k (j+1)))| ≤
      2 * Z + (2/R) * (X*X) + 2 * time k j * (driftCoefficient 1 * X + 3 * scaledAtom S k 1 ω) := by
  intro Y
  let a : Icc (0:ℝ) 1 := ⟨_, threshold_mem S k ω j⟩
  let b : Icc (0:ℝ) 1 := ⟨_, r_time_mem k (j+1)⟩
  let g u := S.wordOrbitTest F (inflowWord u)
  let U u := sourceNumerator S k (g u) j ω / sqrt (population n)
  let D := driftCoefficient 1 * X + 3 * scaledAtom S k 1 ω
  have hD : 0 ≤ D := by
    have := scaledAtom_nonneg S k 1 ω
    unfold D driftCoefficient
    positivity
  have ht := time_nonneg k j
  change |Y a - Y b| ≤ 2 * Z + (2/R) * (X*X) + 2 * time k j * D
  by_cases h : X < R
  · have hab : |a.val - b.val| < R / sqrt (population n) := by
      apply (lt_div_iff₀' (by unfold population; positivity : 0 < sqrt (population n))).mpr
      exact ((scaled_threshold_le S k ω j).trans
        (strictCutError_le_of_words S 0 h₁ k ω j 1 (hX j hj))).trans_lt h
    have hu : |U a - U b| ≤ 2 * Z := hZ a b hab
    have hd (u : Icc (0:ℝ) 1) : |Y u - U u| ≤ time k j * D := by
      change |centeredRecord S k ω j (g u) - U u| ≤ _
      rw [centeredRecord_eq_source_add_drift]
      dsimp only [U]
      rw [add_sub_cancel_left, abs_mul, abs_of_pos (fraction_pos k)]
      have hsum : |∑ i ∈ Finset.range j, predictiveDrift S k ω i (g u)| ≤
          ∑ _i ∈ Finset.range j, D := by
        refine (Finset.abs_sum_le_sum_abs _ _).trans (Finset.sum_le_sum ?_)
        intro i hi
        have hi' := (time_mono k (Finset.mem_range.mp hi).le).trans hj
        exact word_drift_le S hF bF 0 h₁ hrev k hk ω hi' (hX i hi') (inflowWord u)
      rw [Finset.sum_const, Finset.card_range, nsmul_eq_mul] at hsum
      refine (mul_le_mul_of_nonneg_left hsum (fraction_pos k).le).trans ?_
      rw [← mul_assoc, mul_comm (fraction k)]
      exact mul_le_mul_of_nonneg_right (sequential_le_time k j) hD
    have hb := hd b
    rw [abs_sub_comm] at hb
    exact (abs_sub_le _ (U a) _).trans ((add_le_add (hd a)
      ((abs_sub_le _ (U b) _).trans (add_le_add hu hb))).trans
        (by linarith only [show 0 ≤ (2/R)*(X*X) by positivity]))
  · have hy (u : Icc (0:ℝ) 1) : |Y u| ≤ X := hX j hj ⟨1,[.inflow u],by simp⟩
    refine le_add_of_le_of_nonneg (le_add_of_nonneg_of_le (by positivity) ?_) (by positivity)
    refine (abs_sub ..).trans ((add_le_add (hy a) (hy b)).trans ?_)
    rw [div_mul_eq_mul_div, le_div_iff₀ hR]
    linarith only [mul_le_mul_of_nonneg_left (le_of_not_gt h) hx]

end ParticleReview.Growing.Wide
