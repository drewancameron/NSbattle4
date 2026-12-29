module

public import ParticleTimeBandStep
public import ParticleFineDeficit

/-! # The deterministic peak comparison for the time law

Fix a peak asymptotic `(1 - ℓ(z)) / z^p → c` at rank zero, with `p, c > 0`,
and positive ranks `a n → 0`.  For each number of cuts `m` there is `η > 0`
such that, for all large `n` and every point `y` of prior rank strictly below
`(1 + η) * a n`, the scaled likelihood excess
`(L y - ℓ(a n)) / (a n)^p` is within `(3 + c)/(m+1)` of the step function
`timeBandStep p c m` at the relative rank `M.mass y / a n`.  The point of
rank zero is included.  Nothing here refers to the sampler. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Real Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The step function vanishes from one onwards: every level is below one. -/
theorem timeBandStep_eq_zero_of_one_le {p : ℝ} (hp : 0 < p) (c : ℝ) (m : ℕ)
    {w : ℝ} (hw : 1 ≤ w) : timeBandStep p c m w = 0 := by
  unfold timeBandStep
  refine Finset.sum_eq_zero fun i _ => ?_
  have h := (timeBandStepLevel_mem_Ioo hp m i).2
  have hn : ¬ w < timeBandStepLevel p m i := by linarith
  simp [hn]

/-- The peak asymptotic at two ranks: for `0 ≤ z` and `0 < r`, both below the
window, the scaled likelihood excess is within `ε (1 + (z/r)^p)` of the
profile `c (1 - (z/r)^p)`. -/
theorem peak_excess_sub_profile_le {p c ε u : ℝ} (hp : 0 < p)
    (hwin : ∀ z ∈ Set.Ioo (0:ℝ) u, |(1 - M.likelihoodMass z) / z^p - c| < ε)
    {r : ℝ} (hr : 0 < r) (hru : r < u) {y : Point d} (hyu : M.mass y < u) :
    |(M.likelihood y - M.likelihoodMass r) / r^p
        - c * (1 - (M.mass y / r)^p)| ≤ ε * (1 + (M.mass y / r)^p) := by
  have hrp : 0 < r^p := Real.rpow_pos_of_pos hr p
  have hz0 : 0 ≤ M.mass y := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ M.mass y / r := div_nonneg hz0 hr.le
  have hwp0 : 0 ≤ (M.mass y / r)^p := Real.rpow_nonneg hw0 p
  have h1 := (hwin r ⟨hr, hru⟩).le
  have hε : 0 ≤ ε := (abs_nonneg _).trans h1
  have h2 : |(1 - M.likelihood y) / r^p - c * (M.mass y / r)^p|
      ≤ ε * (M.mass y / r)^p := by
    rcases hz0.eq_or_lt with h0 | h0
    · have hL : M.likelihood y = 1 := by
        rw [← M.likelihoodMass_mass, ← h0, likelihoodMass_zero]
      rw [hL, ← h0, zero_div, Real.zero_rpow hp.ne']
      simp
    · have hzp : 0 < (M.mass y)^p := Real.rpow_pos_of_pos h0 p
      have h3 := (hwin _ ⟨h0, hyu⟩).le
      have hwp : (M.mass y / r)^p = (M.mass y)^p / r^p := Real.div_rpow hz0 hr.le p
      have e : (1 - M.likelihood y) / r^p - c * (M.mass y / r)^p =
          ((1 - M.likelihoodMass (M.mass y)) / (M.mass y)^p - c) *
            (M.mass y / r)^p := by
        rw [M.likelihoodMass_mass, hwp]
        field_simp
      rw [e, abs_mul, abs_of_nonneg hwp0]
      exact mul_le_mul_of_nonneg_right h3 hwp0
  have e : (M.likelihood y - M.likelihoodMass r) / r^p
        - c * (1 - (M.mass y / r)^p) =
      ((1 - M.likelihoodMass r) / r^p - c) -
        ((1 - M.likelihood y) / r^p - c * (M.mass y / r)^p) := by
    field_simp
    ring
  rw [e]
  have h4 := abs_le.mp h1
  have h5 := abs_le.mp h2
  rw [abs_le]
  constructor <;> linarith [h4.1, h4.2, h5.1, h5.2]

/-- **Deterministic peak comparison.** Near the peak the scaled likelihood
excess over the level at rank `a n` is uniformly close to the step function
of the relative rank, on the whole strict cut `(1 + η) * a n`. -/
theorem time_band_peak {p c : ℝ} (hp : 0 < p) (hc : 0 < c) (hpk : MeshPeak M p c)
    {a : ℕ → ℝ} (ha : Tendsto a atTop (𝓝 0)) (ha' : ∀ n, 0 < a n) (m : ℕ) :
    ∃ η : ℝ, 0 < η ∧ ∀ᶠ n in atTop, ∀ y : Point d, M.mass y < (1 + η) * a n →
      |(M.likelihood y - M.likelihoodMass (a n)) / (a n)^p
        - timeBandStep p c m (M.mass y / a n)| ≤ (3 + c) / ((m:ℝ) + 1) := by
  have hM : (0:ℝ) < (m:ℝ) + 1 := by positivity
  obtain ⟨e, he⟩ : ∃ e : ℝ, e = 1 / ((m:ℝ) + 1) := ⟨_, rfl⟩
  have he0 : 0 < e := he ▸ one_div_pos.2 hM
  have he1 : e ≤ 1 := by
    rw [he, div_le_one hM]
    linarith [Nat.cast_nonneg (α := ℝ) m]
  have hE : (3 + c) / ((m:ℝ) + 1) = (3 + c) * e := by rw [he]; ring
  have hcE : |c| / ((m:ℝ) + 1) = c * e := by rw [he, abs_of_pos hc]; ring
  obtain ⟨u, hu, hwin⟩ := meshPeak_window M hpk (η := e / 2) (by positivity)
  obtain ⟨B, hB⟩ : ∃ B : ℝ, B = (1 + e) ^ (1 / p) := ⟨_, rfl⟩
  have hB1 : 1 < B := hB ▸ Real.one_lt_rpow (by linarith) (one_div_pos.2 hp)
  have hBp : B ^ p = 1 + e := by
    rw [hB, ← Real.rpow_mul (by linarith), one_div, inv_mul_cancel₀ hp.ne',
      Real.rpow_one]
  refine ⟨B - 1, by linarith, ?_⟩
  have hlim : Tendsto (fun n => B * a n) atTop (𝓝 0) := by
    simpa using ha.const_mul B
  filter_upwards [hlim.eventually_lt_const hu] with n hn y hy
  have han := ha' n
  have hy' : M.mass y < B * a n := by
    have e' : (1 + (B - 1)) * a n = B * a n := by ring
    rwa [e'] at hy
  have hau : a n < u := by nlinarith [hB1, han, hn]
  have hz0 : 0 ≤ M.mass y := ENNReal.toReal_nonneg
  have hw0 : 0 ≤ M.mass y / a n := div_nonneg hz0 han.le
  have hwB : M.mass y / a n < B := (div_lt_iff₀ han).2 hy'
  have hX := abs_le.mp
    (peak_excess_sub_profile_le M hp hwin han hau (hy'.trans hn))
  have hwp0 : 0 ≤ (M.mass y / a n)^p := Real.rpow_nonneg hw0 p
  rw [hE]
  rcases le_or_gt (M.mass y / a n) 1 with hle | hlt
  · have hs := timeBandStep_sub_profile_le hp c m
      (y := M.mass y / a n) ⟨hw0, hle⟩
    rw [hcE, timeBandStepProfile] at hs
    have hs' := abs_le.mp hs
    have hwp1 : (M.mass y / a n)^p ≤ 1 := Real.rpow_le_one hw0 hle hp.le
    have hb : e / 2 * (1 + (M.mass y / a n)^p) ≤ e := by nlinarith
    have hce : 0 ≤ c * e := (mul_pos hc he0).le
    rw [abs_le]
    constructor <;> linarith [hX.1, hX.2, hs'.1, hs'.2]
  · rw [timeBandStep_eq_zero_of_one_le hp c m hlt.le, sub_zero]
    have hwp1 : 1 ≤ (M.mass y / a n)^p := Real.one_le_rpow hlt.le hp.le
    have hwpB : (M.mass y / a n)^p ≤ 1 + e :=
      hBp ▸ Real.rpow_le_rpow hw0 hwB.le hp.le
    have hb : e / 2 * (1 + (M.mass y / a n)^p) ≤ 3 / 2 * e := by nlinarith
    have hc1 : c * ((M.mass y / a n)^p - 1) ≤ c * e :=
      mul_le_mul_of_nonneg_left (by linarith) hc.le
    have hc0 : 0 ≤ c * ((M.mass y / a n)^p - 1) :=
      mul_nonneg hc.le (by linarith)
    have hce : 0 ≤ c * e := (mul_pos hc he0).le
    rw [abs_le]
    constructor <;> linarith [hX.1, hX.2]

end ParticleReview.Shrinking
