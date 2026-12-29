module

public import Mathlib.Analysis.SpecialFunctions.Integrals.Basic
public import Mathlib.Analysis.SpecificLimits.Basic

/-! # The deterministic step variance for the time reduction

For `p > 0` and `m` cuts put `u i = ((i+1)/(m+1))^(1/p)` and
`w i = c/(m+1)`.  The step function `∑ i, w i * 1_{y < u i}`
is within `|c|/(m+1)` of `c * (1 - y^p)` on `[0,1]`.  The weighted
minimum sum is the integral of its square over `[0,1]` and tends to
`c^2 * (2p^2/((1+p)(1+2p)))`.  Nothing here refers to the sampler.
-/

@[expose] public section
noncomputable section
open MeasureTheory Real Filter Topology
namespace ParticleReview.Shrinking

/-- The level `((i+1)/(m+1))^(1/p)` of cut `i` among `m`. -/
def timeBandStepLevel (p : ℝ) (m : ℕ) (i : Fin m) : ℝ :=
  (((i.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ (1 / p)

/-- The common weight `c/(m+1)`. -/
def timeBandStepWeight (c : ℝ) (m : ℕ) (_i : Fin m) : ℝ :=
  c / ((m : ℝ) + 1)

/-- The step function `∑ i, w i * 1_{y < u i}`. -/
def timeBandStep (p c : ℝ) (m : ℕ) (y : ℝ) : ℝ :=
  ∑ i : Fin m, timeBandStepWeight c m i *
    (if y < timeBandStepLevel p m i then 1 else 0)

/-- The limiting profile `c * (1 - y^p)`. -/
def timeBandStepProfile (p c y : ℝ) : ℝ := c * (1 - y ^ p)

/-- The constant `∫₀¹ (1 - y^p)^2 dy = 2p^2/((1+p)(1+2p))`. -/
def timeBandStepConstant (p : ℝ) : ℝ :=
  2 * p ^ 2 / ((1 + p) * (1 + 2 * p))

/-- The weighted minimum sum `∑ i j, w i * w j * min (u i) (u j)`. -/
def timeBandStepVariance (p c : ℝ) (m : ℕ) : ℝ :=
  ∑ i : Fin m, ∑ j : Fin m,
    timeBandStepWeight c m i * timeBandStepWeight c m j *
      min (timeBandStepLevel p m i) (timeBandStepLevel p m j)

variable {p : ℝ}

/-- Every level lies strictly between zero and one. -/
theorem timeBandStepLevel_mem_Ioo (hp : 0 < p) (m : ℕ) (i : Fin m) :
    timeBandStepLevel p m i ∈ Set.Ioo (0 : ℝ) 1 := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hk : (0 : ℝ) < ((i.val + 1 : ℕ) : ℝ) := by positivity
  have hlt : ((i.val + 1 : ℕ) : ℝ) < (m : ℝ) + 1 := by
    have : i.val + 1 < m + 1 := by omega
    exact_mod_cast this
  have hpos : 0 < ((i.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := div_pos hk hM
  have hone : ((i.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) < 1 :=
    (div_lt_one hM).2 hlt
  have hq : 0 < 1 / p := one_div_pos.2 hp
  exact ⟨Real.rpow_pos_of_pos hpos _,
    Real.rpow_lt_one hpos.le hone hq⟩

/-- A point lies strictly below level `i` exactly when the integer part of
`y^p (m+1)` is at most `i`. -/
theorem lt_timeBandStepLevel_iff (hp : 0 < p) (m : ℕ) (i : Fin m)
    {y : ℝ} (hy : 0 ≤ y) :
    y < timeBandStepLevel p m i ↔ ⌊y ^ p * ((m : ℝ) + 1)⌋₊ ≤ i.val := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have ht : 0 ≤ y ^ p * ((m : ℝ) + 1) :=
    mul_nonneg (Real.rpow_nonneg hy p) hM.le
  have hk : (0 : ℝ) ≤ ((i.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1) := by positivity
  unfold timeBandStepLevel
  rw [one_div, Real.lt_rpow_inv_iff_of_pos hy hk hp, lt_div_iff₀ hM,
    ← Nat.floor_lt ht]
  omega

private lemma sum_range_le_ite (n m : ℕ) :
    ∑ k ∈ Finset.range m, (if n ≤ k then (1 : ℝ) else 0)
      = ((m - n : ℕ) : ℝ) := by
  induction m with
  | zero => simp
  | succ m ih =>
    rw [Finset.sum_range_succ, ih]
    split_ifs with h
    · rw [Nat.succ_sub h]; push_cast; ring
    · have h1 : m - n = 0 := by omega
      have h2 : m + 1 - n = 0 := by omega
      simp [h1, h2]

/-- The step function counts the levels above `y`. -/
theorem timeBandStep_eq_count (hp : 0 < p) (c : ℝ) (m : ℕ)
    {y : ℝ} (hy : 0 ≤ y) :
    timeBandStep p c m y =
      c / ((m : ℝ) + 1) *
        ((m - ⌊y ^ p * ((m : ℝ) + 1)⌋₊ : ℕ) : ℝ) := by
  unfold timeBandStep timeBandStepWeight
  rw [← Finset.mul_sum]
  congr 1
  rw [← sum_range_le_ite,
    ← Fin.sum_univ_eq_sum_range
      (fun k => if ⌊y ^ p * ((m : ℝ) + 1)⌋₊ ≤ k then (1 : ℝ) else 0) m]
  refine Finset.sum_congr rfl fun i _ => ?_
  simp only [lt_timeBandStepLevel_iff hp m i hy]

/-- The step function is uniformly within `|c|/(m+1)` of the profile
on `[0,1]`. -/
theorem timeBandStep_sub_profile_le (hp : 0 < p) (c : ℝ) (m : ℕ)
    {y : ℝ} (hy : y ∈ Set.Icc (0 : ℝ) 1) :
    |timeBandStep p c m y - timeBandStepProfile p c y|
      ≤ |c| / ((m : ℝ) + 1) := by
  obtain ⟨hy0, hy1⟩ := hy
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hyp0 : 0 ≤ y ^ p := Real.rpow_nonneg hy0 p
  have hyp1 : y ^ p ≤ 1 := Real.rpow_le_one hy0 hy1 hp.le
  rw [timeBandStep_eq_count hp c m hy0, timeBandStepProfile]
  set t : ℝ := y ^ p * ((m : ℝ) + 1) with ht
  set n : ℕ := ⌊t⌋₊ with hn
  have ht0 : 0 ≤ t := mul_nonneg hyp0 hM.le
  have htM : t ≤ (m : ℝ) + 1 := by
    rw [ht]; nlinarith
  have hfl : (n : ℝ) ≤ t := Nat.floor_le ht0
  have hfu : t < (n : ℝ) + 1 := Nat.lt_floor_add_one t
  have key : |((m - n : ℕ) : ℝ) - ((m : ℝ) + 1 - t)| ≤ 1 := by
    rw [abs_le]
    rcases le_or_gt n m with h | h
    · rw [Nat.cast_sub h]; constructor <;> linarith
    · have h1 : m - n = 0 := by omega
      have h2 : (m : ℝ) + 1 ≤ (n : ℝ) := by exact_mod_cast h
      rw [h1]
      simp only [Nat.cast_zero]
      constructor <;> linarith
  have hcM : c / ((m : ℝ) + 1) * ((m : ℝ) + 1) = c :=
    div_mul_cancel₀ c hM.ne'
  have e : c / ((m : ℝ) + 1) * ((m - n : ℕ) : ℝ) - c * (1 - y ^ p)
      = c / ((m : ℝ) + 1) * (((m - n : ℕ) : ℝ) - ((m : ℝ) + 1 - t)) := by
    calc c / ((m : ℝ) + 1) * ((m - n : ℕ) : ℝ) - c * (1 - y ^ p)
        = c / ((m : ℝ) + 1) * ((m - n : ℕ) : ℝ)
            - c / ((m : ℝ) + 1) * ((m : ℝ) + 1) * (1 - y ^ p) := by
          rw [hcM]
      _ = c / ((m : ℝ) + 1) *
            (((m - n : ℕ) : ℝ) - ((m : ℝ) + 1 - t)) := by
          rw [ht]; ring
  rw [e, abs_mul, abs_div, abs_of_pos hM]
  calc |c| / ((m : ℝ) + 1) * |((m - n : ℕ) : ℝ) - ((m : ℝ) + 1 - t)|
      ≤ |c| / ((m : ℝ) + 1) * 1 :=
        mul_le_mul_of_nonneg_left key (div_nonneg (abs_nonneg c) hM.le)
    _ = |c| / ((m : ℝ) + 1) := mul_one _

private lemma intervalIntegrable_lt_ite (a c : ℝ) :
    IntervalIntegrable (fun y : ℝ => if y < a then c else 0) volume 0 1 := by
  have h : IntervalIntegrable (fun _ : ℝ => c) volume 0 1 :=
    intervalIntegrable_const
  have e : (fun y : ℝ => if y < a then c else 0)
      = (Set.Iio a).indicator (fun _ => c) := by
    ext y; simp [Set.indicator]
  rw [e]
  exact ⟨h.1.indicator measurableSet_Iio, h.2.indicator measurableSet_Iio⟩

private lemma intervalIntegrable_finset_sum {ι : Type*} (s : Finset ι)
    (F : ι → ℝ → ℝ) (h : ∀ i ∈ s, IntervalIntegrable (F i) volume 0 1) :
    IntervalIntegrable (fun y => ∑ i ∈ s, F i y) volume 0 1 := by
  have h' := IntervalIntegrable.sum s h
  have e : (fun y => ∑ i ∈ s, F i y) = ∑ i ∈ s, F i := by
    ext y; rw [Finset.sum_apply]
  rw [e]; exact h'

private lemma integral_lt_ite {a : ℝ} (c : ℝ) (h0 : 0 ≤ a) (h1 : a ≤ 1) :
    ∫ y in (0 : ℝ)..1, (if y < a then c else 0) = c * a := by
  rw [intervalIntegral.integral_of_le zero_le_one]
  have e : (fun y : ℝ => if y < a then c else 0)
      = (Set.Iio a).indicator (fun _ => c) := by
    ext y; simp [Set.indicator]
  rw [e, setIntegral_indicator measurableSet_Iio, setIntegral_const]
  have hs : Set.Ioc (0 : ℝ) 1 ∩ Set.Iio a = Set.Ioo 0 a := by
    ext y
    simp only [Set.mem_inter_iff, Set.mem_Ioc, Set.mem_Iio, Set.mem_Ioo]
    constructor
    · rintro ⟨⟨h, -⟩, h'⟩; exact ⟨h, h'⟩
    · rintro ⟨h, h'⟩; exact ⟨⟨h, by linarith⟩, h'⟩
  rw [hs, Real.volume_real_Ioo_of_le h0, sub_zero, smul_eq_mul, mul_comm]

/-- The square of the step function as a double sum of indicators. -/
theorem timeBandStep_sq (p c : ℝ) (m : ℕ) (y : ℝ) :
    timeBandStep p c m y ^ 2 =
      ∑ i : Fin m, ∑ j : Fin m,
        (if y < min (timeBandStepLevel p m i) (timeBandStepLevel p m j)
          then timeBandStepWeight c m i * timeBandStepWeight c m j else 0) := by
  rw [pow_two, timeBandStep, Finset.sum_mul_sum]
  refine Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => ?_
  by_cases hi : y < timeBandStepLevel p m i <;>
    by_cases hj : y < timeBandStepLevel p m j <;>
    simp [hi, hj, lt_min_iff]

/-- The squared step function is integrable on `[0,1]`. -/
theorem timeBandStep_sq_intervalIntegrable (p c : ℝ) (m : ℕ) :
    IntervalIntegrable (fun y => timeBandStep p c m y ^ 2) volume 0 1 := by
  simp_rw [timeBandStep_sq]
  refine intervalIntegrable_finset_sum _ _ fun i _ => ?_
  exact intervalIntegrable_finset_sum _ _ fun j _ =>
    intervalIntegrable_lt_ite _ _

/-- **The step variance integral.** The weighted minimum sum is the
integral of the squared step function over `[0,1]`. -/
theorem timeBandStepVariance_eq_integral (hp : 0 < p) (c : ℝ) (m : ℕ) :
    timeBandStepVariance p c m =
      ∫ y in (0 : ℝ)..1, timeBandStep p c m y ^ 2 := by
  simp_rw [timeBandStep_sq]
  rw [intervalIntegral.integral_finsetSum]
  · unfold timeBandStepVariance
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [intervalIntegral.integral_finsetSum]
    · refine Finset.sum_congr rfl fun j _ => ?_
      have hi := timeBandStepLevel_mem_Ioo hp m i
      have hj := timeBandStepLevel_mem_Ioo hp m j
      rw [integral_lt_ite _ (le_min hi.1.le hj.1.le)
        ((min_le_left _ _).trans hi.2.le)]
    · intro j _; exact intervalIntegrable_lt_ite _ _
  · intro i _
    exact intervalIntegrable_finset_sum _ _ fun j _ =>
      intervalIntegrable_lt_ite _ _

/-- The squared profile integrates to `c^2 * 2p^2/((1+p)(1+2p))`. -/
theorem timeBandStepProfile_sq_integral (hp : 0 < p) (c : ℝ) :
    ∫ y in (0 : ℝ)..1, timeBandStepProfile p c y ^ 2 =
      c ^ 2 * timeBandStepConstant p := by
  have h1 : (-1 : ℝ) < p := by linarith
  have h2 : (-1 : ℝ) < p * 2 := by linarith
  have hcongr : ∫ y in (0 : ℝ)..1, timeBandStepProfile p c y ^ 2 =
      ∫ y in (0 : ℝ)..1,
        ((c ^ 2 - 2 * c ^ 2 * y ^ p) + c ^ 2 * y ^ (p * 2)) := by
    refine intervalIntegral.integral_congr fun y hy => ?_
    rw [Set.uIcc_of_le zero_le_one] at hy
    have hsq : y ^ (p * 2) = (y ^ p) ^ 2 := by
      rw [Real.rpow_mul hy.1, Real.rpow_two]
    simp only [timeBandStepProfile, hsq]
    ring
  have i1 : IntervalIntegrable (fun y : ℝ => y ^ p) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h1
  have i2 : IntervalIntegrable (fun y : ℝ => y ^ (p * 2)) volume 0 1 :=
    intervalIntegral.intervalIntegrable_rpow' h2
  have ic : IntervalIntegrable (fun _ : ℝ => c ^ 2) volume 0 1 :=
    intervalIntegrable_const
  rw [hcongr,
    intervalIntegral.integral_add (ic.sub (i1.const_mul _)) (i2.const_mul _),
    intervalIntegral.integral_sub ic (i1.const_mul _),
    intervalIntegral.integral_const_mul, intervalIntegral.integral_const_mul,
    integral_rpow (Or.inl h1), integral_rpow (Or.inl h2),
    intervalIntegral.integral_const, Real.one_rpow, Real.one_rpow,
    Real.zero_rpow (by linarith), Real.zero_rpow (by linarith),
    timeBandStepConstant]
  have a1 : p + 1 ≠ 0 := by linarith
  have a2 : p * 2 + 1 ≠ 0 := by linarith
  have a3 : 1 + p ≠ 0 := by linarith
  have a4 : 1 + 2 * p ≠ 0 := by linarith
  simp only [sub_zero, smul_eq_mul, one_mul]
  field_simp
  ring

/-- Explicit rate for the step variance. -/
theorem timeBandStepVariance_sub_le (hp : 0 < p) (c : ℝ) (m : ℕ) :
    |timeBandStepVariance p c m - c ^ 2 * timeBandStepConstant p|
      ≤ |c| / ((m : ℝ) + 1) * (|c| / ((m : ℝ) + 1) + 2 * |c|) := by
  have hM : (0 : ℝ) < (m : ℝ) + 1 := by positivity
  have hε : 0 ≤ |c| / ((m : ℝ) + 1) := div_nonneg (abs_nonneg c) hM.le
  have hcont : Continuous fun y : ℝ => timeBandStepProfile p c y ^ 2 :=
    (continuous_const.mul
      (continuous_const.sub (Real.continuous_rpow_const hp.le))).pow 2
  rw [timeBandStepVariance_eq_integral hp, ← timeBandStepProfile_sq_integral hp,
    ← intervalIntegral.integral_sub (timeBandStep_sq_intervalIntegrable p c m)
      (hcont.intervalIntegrable 0 1), ← Real.norm_eq_abs]
  have hb := intervalIntegral.norm_integral_le_of_norm_le_const
    (a := (0 : ℝ)) (b := 1)
    (C := |c| / ((m : ℝ) + 1) * (|c| / ((m : ℝ) + 1) + 2 * |c|))
    (f := fun y => timeBandStep p c m y ^ 2 - timeBandStepProfile p c y ^ 2) ?_
  · simpa using hb
  intro y hy
  rw [Set.uIoc_of_le zero_le_one] at hy
  have hy' : y ∈ Set.Icc (0 : ℝ) 1 := ⟨hy.1.le, hy.2⟩
  have hgG := timeBandStep_sub_profile_le hp c m hy'
  have hyp0 : 0 ≤ y ^ p := Real.rpow_nonneg hy'.1 p
  have hyp1 : y ^ p ≤ 1 := Real.rpow_le_one hy'.1 hy'.2 hp.le
  have hG : |timeBandStepProfile p c y| ≤ |c| := by
    rw [timeBandStepProfile, abs_mul]
    have : |1 - y ^ p| ≤ 1 := by
      rw [abs_le]; constructor <;> linarith
    calc |c| * |1 - y ^ p| ≤ |c| * 1 :=
          mul_le_mul_of_nonneg_left this (abs_nonneg c)
      _ = |c| := mul_one _
  have hfac : timeBandStep p c m y ^ 2 - timeBandStepProfile p c y ^ 2 =
      (timeBandStep p c m y - timeBandStepProfile p c y) *
        ((timeBandStep p c m y - timeBandStepProfile p c y)
          + 2 * timeBandStepProfile p c y) := by ring
  rw [Real.norm_eq_abs, hfac, abs_mul]
  refine mul_le_mul hgG ?_ (abs_nonneg _) hε
  have b1 := abs_le.mp hgG
  have b2 := abs_le.mp hG
  rw [abs_le]
  constructor <;> linarith [b1.1, b1.2, b2.1, b2.2]

/-- **Convergence of the step variance.** -/
theorem timeBandStepVariance_tendsto (hp : 0 < p) (c : ℝ) :
    Tendsto (fun m : ℕ => timeBandStepVariance p c m) atTop
      (𝓝 (c ^ 2 * timeBandStepConstant p)) := by
  have h0 : Tendsto (fun m : ℕ => |c| / ((m : ℝ) + 1)) atTop (𝓝 0) := by
    have h := (tendsto_one_div_add_atTop_nhds_zero_nat (𝕜 := ℝ)).const_mul |c|
    simp only [mul_zero, mul_one_div] at h
    exact h
  have h1 : Tendsto (fun m : ℕ =>
      |c| / ((m : ℝ) + 1) * (|c| / ((m : ℝ) + 1) + 2 * |c|)) atTop (𝓝 0) := by
    have h := h0.mul (h0.add (tendsto_const_nhds (x := 2 * |c|)))
    simp only [zero_mul] at h
    exact h
  rw [tendsto_iff_norm_sub_tendsto_zero]
  refine squeeze_zero (fun m => norm_nonneg _) (fun m => ?_) h1
  rw [Real.norm_eq_abs]
  exact timeBandStepVariance_sub_le hp c m

/-- The convergence with the levels and weights written out. -/
theorem time_band_step_variance {p : ℝ} (hp : 0 < p) (c : ℝ) :
    Tendsto (fun m : ℕ => ∑ i : Fin m, ∑ j : Fin m,
        c / ((m : ℝ) + 1) * (c / ((m : ℝ) + 1)) *
          min ((((i.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ (1 / p))
            ((((j.val + 1 : ℕ) : ℝ) / ((m : ℝ) + 1)) ^ (1 / p)))
      atTop (𝓝 (c ^ 2 * (2 * p ^ 2 / ((1 + p) * (1 + 2 * p))))) :=
  timeBandStepVariance_tendsto hp c

end ParticleReview.Shrinking
