module

public import ParticleOccupancyReciprocalCount
public import CutoffFluctuationMoment
public import ConditionalBirth

/-! # Empirical moments of the scaled ranks on the Gaussian row

For a scale `L` and exponent `p`, average `(L z)^p` over the live labels,
counting every copy. The moment is at most the same power of the scaled
maximum rank. If the strict cut at `b / L` holds only a small fraction of the
labels, the moment is at least `a ^ p` for any fixed `a < b`. Both comparisons
hold on every stream and at every event index. -/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Empirical `p`th moment of the live ranks scaled by `L`, counting every copy. -/
def fineMoment (M : Model d) (L p : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) : ℝ :=
  (∑ i, (L * M.mass (live M.toSamplerData n ω k i)) ^ p) / population n

private theorem mass_nonneg (M : Model d) (x : Point d) : 0 ≤ M.mass x :=
  ENNReal.toReal_nonneg

private theorem population_pos (n : ℕ) : 0 < population n := by
  unfold population
  positivity

private theorem card_label (n : ℕ) : (Fintype.card (Label n) : ℝ) = population n := by
  simp [Label, population]

theorem fineMoment_nonneg (M : Model d) {L : ℝ} (hL : 0 ≤ L) (p : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) : 0 ≤ fineMoment M L p n ω k :=
  div_nonneg (Finset.sum_nonneg fun _ _ =>
    Real.rpow_nonneg (mul_nonneg hL (mass_nonneg M _)) p) (population_pos n).le

theorem fineMoment_measurable (M : Model d) (L p : ℝ) (n k : ℕ) :
    Measurable (fun ω => fineMoment M L p n ω k) := by
  unfold fineMoment
  refine (Finset.measurable_fun_sum _ fun i _ => ?_).div_const _
  exact ((M.measurable_mass.comp ((measurable_pi_apply i).comp
    (measurable_live M.toSamplerData n k))).const_mul L).pow_const p

/-- The empirical moment is at most the power of the scaled maximum rank. -/
theorem fineMoment_le (M : Model d) {L p : ℝ} (hL : 0 < L) (hp : 0 < p) (n : ℕ)
    (ω : Noise M.toSamplerData n) (k : ℕ) :
    fineMoment M L p n ω k ≤ (L * currentMass M n ω k) ^ p := by
  unfold fineMoment
  rw [div_le_iff₀ (population_pos n)]
  calc ∑ i, (L * M.mass (live M.toSamplerData n ω k i)) ^ p
      ≤ ∑ _i : Label n, (L * currentMass M n ω k) ^ p :=
        Finset.sum_le_sum fun i _ => Real.rpow_le_rpow
          (mul_nonneg hL.le (mass_nonneg M _))
          (mul_le_mul_of_nonneg_left (mass_live_le_currentMass M n ω k i) hL.le) hp.le
    _ = (L * currentMass M n ω k) ^ p * population n := by
        rw [Finset.sum_const, Finset.card_univ, nsmul_eq_mul, card_label, mul_comm]

/-- Each label outside the strict cut at `b / L` contributes at least `b ^ p`. -/
theorem fineMoment_count (M : Model d) {L p b : ℝ} (hL : 0 < L) (hp : 0 < p) (hb : 0 < b)
    (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ) :
    b ^ p * (1 - strictCount M (b / L) n ω k / population n) ≤ fineMoment M L p n ω k := by
  have hN := population_pos n
  have hterm (i : Label n) : b ^ p * (1 - rankMark M (b / L) (live M.toSamplerData n ω k i)) ≤
      (L * M.mass (live M.toSamplerData n ω k i)) ^ p := by
    by_cases h : M.mass (live M.toSamplerData n ω k i) < b / L
    · have h1 : rankMark M (b / L) (live M.toSamplerData n ω k i) = 1 := ite_eq_left h
      rw [h1, sub_self, mul_zero]
      exact Real.rpow_nonneg (mul_nonneg hL.le (mass_nonneg M _)) p
    · have h0 : rankMark M (b / L) (live M.toSamplerData n ω k i) = 0 := ite_eq_right h
      rw [h0, sub_zero, mul_one]
      refine Real.rpow_le_rpow hb.le ?_ hp.le
      have := (div_le_iff₀ hL).mp (not_lt.mp h)
      linarith
  have hsum : b ^ p * (population n - strictCount M (b / L) n ω k) ≤
      ∑ i, (L * M.mass (live M.toSamplerData n ω k i)) ^ p := by
    refine le_of_eq_of_le ?_ (Finset.sum_le_sum fun i _ => hterm i)
    rw [← Finset.mul_sum, Finset.sum_sub_distrib, Finset.sum_const, Finset.card_univ,
      nsmul_eq_mul, card_label, mul_one]
    rfl
  unfold fineMoment
  rw [le_div_iff₀ hN]
  refine le_of_eq_of_le ?_ hsum
  field_simp

/-- If only a small fraction of the labels lies strictly inside `b / L`, the empirical
moment is at least `a ^ p`. The fraction depends only on `p`, `a` and `b`. -/
theorem fineMoment_lower (M : Model d) {p a b : ℝ} (hp : 0 < p) (ha : 0 < a) (hab : a < b) :
    ∃ ε : ℝ, 0 < ε ∧ ∀ {L : ℝ}, 0 < L → ∀ (n : ℕ) (ω : Noise M.toSamplerData n) (k : ℕ),
      strictCount M (b / L) n ω k / population n < ε → a ^ p ≤ fineMoment M L p n ω k := by
  have hb : 0 < b := ha.trans hab
  have hbp : 0 < b ^ p := Real.rpow_pos_of_pos hb p
  have hlt : a ^ p < b ^ p := Real.rpow_lt_rpow ha.le hab hp
  refine ⟨1 - a ^ p / b ^ p, sub_pos.mpr ((div_lt_one hbp).mpr hlt), ?_⟩
  intro L hL n ω k h
  refine le_trans ?_ (fineMoment_count M hL hp hb n ω k)
  have h1 : a ^ p / b ^ p ≤ 1 - strictCount M (b / L) n ω k / population n := by linarith
  calc a ^ p = b ^ p * (a ^ p / b ^ p) := by field_simp
    _ ≤ b ^ p * (1 - strictCount M (b / L) n ω k / population n) :=
        mul_le_mul_of_nonneg_left h1 hbp.le

end ParticleReview.Shrinking
