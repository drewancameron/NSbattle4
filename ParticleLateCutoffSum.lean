module

public import ParticleHorizonCut

/-! # Summing physical cutoffs through twice the population logarithm

Use relative cutoff control up to the shorter horizon where a fourth
moment gives failure probability of order 1/N. Monotonicity controls
all later cutoffs and the exponential tail compensates for their number.
The constant is independent of the row and the endpoint. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d} (S : RefreshSchedule M)

private theorem cutoff_mesh_sum (n k : ℕ) :
    (∑ i ∈ Finset.range (k+1), r (i / population n) / population n) ≤ 2 := by
  let v := fun i : ℕ => r (i / population n)
  have h (i : ℕ) : v (i+1) / population n ≤ v i - v (i+1) := by
    have he : v (i+1) * exp (1 / population n) = v i := by
      unfold v r
      rw [← exp_add]
      push_cast
      congr 1
      ring
    have h := mul_le_mul_of_nonneg_left (add_one_le_exp (1 / population n))
      (show 0 ≤ v (i+1) from (exp_pos _).le)
    rw [he,mul_add,mul_one,← mul_div_assoc,mul_one] at h
    exact le_sub_iff_add_le.mpr h
  have hz : v 0 = 1 := by simp [v,r]
  have hs := Finset.sum_le_sum (s := Finset.range k) fun i _ => h i
  rw [Finset.sum_range_sub' v,hz] at hs
  rw [Finset.sum_range_succ']
  change (∑ i ∈ Finset.range k, v (i+1) / population n) + v 0 / population n ≤ 2
  rw [hz]
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  linarith only [hs,show 0 < v k from exp_pos _,one_div_le_one_div_of_le zero_lt_one hN]

private theorem cutoff_terminal_sum (n k : ℕ) (hk : (k:ℝ) ≤ 2 * population n * log (population n))
    {a : ℝ} (ha : 0 < a) :
    let H := log (population n) / (4*a)
    (∑ _i ∈ Finset.range (k+1), r H / population n) ≤ 8*a + 1 := by
  intro H
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hH : 0 ≤ H := div_nonneg (log_nonneg hN) (by positivity)
  have he : H * r H ≤ 1 := by
    rw [r,exp_neg,← div_eq_mul_inv,div_le_one (exp_pos _)]
    linarith [Real.add_one_le_exp H]
  have ht : r H ≤ 1 := exp_le_one_iff.mpr (neg_nonpos.mpr hH)
  have heq : 8*a*H = 2 * log (population n) := by unfold H; field_simp; ring
  have hh : (k:ℝ) / population n ≤ 8*a*H := by
    rw [heq,div_le_iff₀ hp]
    linarith only [hk]
  have hf : ((k:ℝ)+1) / population n ≤ 8*a*H + 1 := by
    rw [add_div]
    exact add_le_add hh ((div_le_one hp).mpr hN)
  simp only [Finset.sum_const,Finset.card_range,nsmul_eq_mul,Nat.cast_add,Nat.cast_one]
  rw [← mul_div_assoc,← div_mul_eq_mul_div]
  refine (mul_le_mul_of_nonneg_right hf (show 0 ≤ r H from (exp_pos _).le)).trans ?_
  linarith only [ht,mul_le_mul_of_nonneg_left he (show 0 ≤ 8*a by positivity)]

private theorem cutoff_prefix_bound (n k : ℕ) (ω : Noise M.toSamplerData n)
    (hk : (k:ℝ) ≤ 2 * population n * log (population n)) {a : ℝ} (ha : 0 < a)
    (h : ∀ t ∈ Icc 0 (log (population n) / (4*a)),
      |S.currentMass n ω (completed n t) / r t - 1| < 1) :
    (∑ i ∈ Finset.range (k+1), S.currentMass n ω i / population n) ≤ 2 * (2 + (8*a+1)) := by
  let H := log (population n) / (4*a)
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hH : 0 ≤ H := div_nonneg (log_nonneg hN) (by positivity)
  have he (t : ℝ) (ht : t ∈ Icc 0 H) : S.currentMass n ω (completed n t) ≤ 2 * r t :=
    (div_le_iff₀ (show 0 < r t from exp_pos _)).mp (by linarith [(abs_lt.mp (h t ht)).2])
  have hu (i : ℕ) : S.currentMass n ω i / population n ≤
      2 * (r (i / population n) / population n + r H / population n) := by
    rw [← add_div,← mul_div_assoc]
    apply div_le_div_of_nonneg_right _ hp.le
    rcases le_total (i / population n) H with hle|hle
    · have hs := he _ ⟨by positivity,hle⟩
      rw [completed_grid] at hs
      linarith only [hs,show 0 < r H from exp_pos _]
    · have hi : completed n H ≤ i := by
        rw [← completed_grid n i]
        exact Nat.floor_mono (mul_le_mul_of_nonneg_left hle hp.le)
      have hs := (S.antitone_currentMass n ω hi).trans (he H ⟨hH,le_rfl⟩)
      linarith only [hs,show 0 < r (i / population n) from exp_pos _]
  refine (Finset.sum_le_sum fun i _ => hu i).trans ?_
  rw [← Finset.mul_sum,Finset.sum_add_distrib]
  exact mul_le_mul_of_nonneg_left (add_le_add (cutoff_mesh_sum n k)
    (cutoff_terminal_sum n k hk ha)) two_pos.le

/-- A single exceptional event covers every prefix of the given length. -/
theorem cutoff_sum_bound (hrev : S.Reversible) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ n : ℕ, (runLaw M.toSamplerData n).real {ω |
      ∃ k : ℕ, (k:ℝ) ≤ 2 * population n * log (population n) ∧
        A < ∑ i ∈ Finset.range (k+1), S.currentMass n ω i / population n} ≤ A / population n := by
  obtain ⟨C,hC,h⟩ := relative_cutoff_bound S hrev 4 (by decide)
  let a := recordExponent M
  have ha : 0 < a := recordExponent_pos M
  let A := max (C ^ 4) (2 * (2 + (8*a+1)))
  refine ⟨A,by unfold A; positivity,?_⟩
  intro n
  let H := log (population n) / (4*a)
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hN
  have hH : 0 ≤ H := div_nonneg (log_nonneg hN) (by positivity)
  have he : exp (a*H) ^ 4 = population n := by
    rw [← Real.exp_nat_mul,show ((4:ℕ):ℝ) * (a*H) = log (population n) by
      unfold H; push_cast; field_simp,exp_log hp]
  have hh := h hH n zero_lt_one
  rw [min_self,mul_one,div_pow,mul_pow,he,
    show sqrt (population n)^4 = population n ^ 2 by
      rw [show 4 = 2*2 from rfl,pow_mul,sq_sqrt hp.le],
    show C^4 * population n / population n^2 = C^4 / population n by field_simp] at hh
  refine (measureReal_mono ?_).trans (hh.trans (div_le_div_of_nonneg_right
    (le_max_left _ _) hp.le))
  rintro ω ⟨k,hk,hbad⟩
  by_contra hmiss
  refine hbad.not_ge ((cutoff_prefix_bound S n k ω hk ha ?_).trans (le_max_right _ _))
  intro t ht
  exact lt_of_not_ge fun hbad => hmiss ⟨t,ht,Or.inl hbad⟩

theorem gaussian_cutoff_sum (M : Model d) :
    ∃ A : ℝ, 0 ≤ A ∧ ∀ᶠ n in atTop, ∀ k : ℕ, (k:ℝ) ≤ 2 * population n * log (population n) →
      (runLaw M.toSamplerData n).real {ω | A < ∑ i ∈ Finset.range (k+1),
        (RefreshSchedule.gaussian M).currentMass n ω i / population n} ≤ A / population n := by
  obtain ⟨A,hA,h⟩ := cutoff_sum_bound _ (RefreshSchedule.gaussian_reversible M)
  refine ⟨A,hA,Eventually.of_forall fun n k hk => (measureReal_mono ?_).trans (h n)⟩
  exact fun _ hω => ⟨k,hk,hω⟩

end ParticleReview.Shrinking
