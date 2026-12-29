module

public import ParticleHorizonCut
public import ParticleLateUniform

/-! # A summable envelope for the physical cutoff

Compare at a fraction of the elapsed time, where the logarithmic
horizon estimate still applies. Monotonicity transports the estimate
through twice the population logarithm, with a summable exponential
envelope independent of the row. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Set Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} {M : Model d}

/-- Include the first event beyond twice the population logarithm. -/
def meshEnd (n : ℕ) := completed n (2 * log (population n)) + 1

theorem meshEnd_weight (n : ℕ) :
    population n * remainingWeight n (meshEnd n) ≤ 1 / population n := by
  have hn : 0 < population n := by unfold population; positivity
  have he : 2 * log (population n) ≤ (meshEnd n : ℝ) / population n := by
    rw [le_div_iff₀' hn,meshEnd,Nat.cast_add,Nat.cast_one]
    exact (Nat.lt_floor_add_one _).le
  calc
    _ ≤ population n * exp (-(2 * log (population n))) := by
      apply mul_le_mul_of_nonneg_left _ hn.le
      rw [remainingWeight,neg_div]
      exact exp_le_exp.mpr (neg_le_neg he)
    _ = _ := by rw [exp_neg,two_mul,exp_add,exp_log hn]; field_simp

private theorem sum_exp_mesh {c : ℝ} (hc : 0 < c) (n j k : ℕ) (hjk : j ≤ k) :
    ∑ i ∈ Finset.Ico j k, exp (-(c * (i / population n))) / population n ≤
      (1+1/c) * exp (-(c * (j / population n))) := by
  let v := fun i : ℕ => exp (-(c * (i / population n)))
  have hn : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hp := zero_lt_one.trans_le hn
  have h (i : ℕ) : v i / population n ≤ (1+1/c) * (v i - v (i+1)) := by
    have he : v (i+1) * exp (c / population n) = v i := by
      unfold v
      rw [← exp_add]
      push_cast
      congr 1
      ring
    have hs := mul_le_mul_of_nonneg_left (add_one_le_exp (c / population n))
      (show 0 ≤ v (i+1) from exp_nonneg _)
    rw [he,mul_add,mul_one] at hs
    have ht : v (i+1) / population n ≤ 1/c * (v i - v (i+1)) := by
      rw [div_mul_eq_mul_div,one_mul,le_div_iff₀ hc]
      rw [div_mul_eq_mul_div, mul_div_assoc]
      linarith only [hs]
    have hv : v (i+1) ≤ v i := by
      linarith only [hs,mul_nonneg (show 0 ≤ v (i+1) from exp_nonneg _)
        (div_pos hc hp).le]
    have hu := div_le_self (sub_nonneg.mpr hv) hn
    rw [sub_div] at hu
    linarith only [ht,hu]
  refine (Finset.sum_le_sum (s := Finset.Ico j k) (fun i _ => h i)).trans ?_
  rw [← Finset.mul_sum,Finset.sum_Ico_eq_sub _ hjk,Finset.sum_range_sub',
    Finset.sum_range_sub']
  apply mul_le_mul_of_nonneg_left _ (by positivity)
  change v 0 - v k - (v 0 - v j) ≤ v j
  linarith only [show 0 ≤ v k from exp_nonneg _]

theorem meshCutoff_tail (S : RefreshSchedule M) (hrev : S.Reversible) :
    ∃ c : ℝ, 0 < c ∧ Tendsto (fun n => (runLaw M.toSamplerData n).real
      {ω | ∃ j k : ℕ, j ≤ k ∧ k ≤ meshEnd n ∧
        2 * ((1+1/c) * exp (-(c * (j / population n)))) <
          ∑ i ∈ Finset.Ico j k, S.currentMass n ω i / population n}) atTop (𝓝 0) := by
  have hA := recordExponent_pos M
  let c := min 1 ((1 / (2 * recordExponent M)) / 4)
  have hc : 0 < c := by unfold c; positivity
  have hsmall : 2*c < 1/(2 * recordExponent M) := by
    have hp : 0 < 1/(2 * recordExponent M) := by positivity
    linarith only [hp,show c ≤ _ from min_le_right (1:ℝ) ((1/(2*recordExponent M))/4)]
  refine ⟨c,hc,squeeze_zero (fun _ => measureReal_nonneg) ?_
    (relative_cutoff_log S hrev (by positivity) hsmall zero_lt_one)⟩
  intro n
  have hn : 0 < population n := by unfold population; positivity
  have hl := log_nonneg (show 1 ≤ population n by
    unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
  refine measureReal_mono ?_
  rintro ω ⟨j,k,hjk,hk,hbad⟩
  by_contra h
  apply hbad.not_ge
  apply le_trans _ (mul_le_mul_of_nonneg_left (sum_exp_mesh hc n j k hjk) two_pos.le)
  rw [Finset.mul_sum]
  apply Finset.sum_le_sum
  intro i hi
  let t := c * (i / population n)
  have hi' : i ≤ completed n (2 * log (population n)) :=
    Nat.le_of_lt_succ (lt_of_lt_of_le (Finset.mem_Ico.mp hi).2 hk)
  have hi'' : i / population n ≤ 2 * log (population n) :=
    (div_le_iff₀' hn).mpr ((Nat.cast_le.mpr hi').trans (Nat.floor_le (by positivity)))
  have ht : t ∈ Icc 0 (2*c * log (population n)) :=
    ⟨by unfold t; positivity,(mul_le_mul_of_nonneg_left hi'' hc.le).trans_eq (by ring)⟩
  have hu : completed n t ≤ i := by
    conv_rhs => rw [← completed_grid n i]
    exact Nat.floor_mono (mul_le_mul_of_nonneg_left
      (mul_le_of_le_one_left (by positivity) (show c ≤ 1 from min_le_left ..)) hn.le)
  have hs : |S.currentMass n ω (completed n t) / r t - 1| < 1 :=
    lt_of_not_ge fun hh => h ⟨t,ht,Or.inl hh⟩
  have he : S.currentMass n ω (completed n t) ≤ 2 * r t :=
    (div_le_iff₀ (show 0 < r t from exp_pos _)).mp (by linarith [(abs_lt.mp hs).2])
  rw [← mul_div_assoc]
  exact div_le_div_of_nonneg_right ((S.antitone_currentMass n ω hu).trans he) hn.le

end ParticleReview.Shrinking
