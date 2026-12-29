module

public import ParticleGrowingDrift
public import ParticleGrowingBinBound
public import RefreshOrbit

/-! # A uniform one-step estimate for arbitrary batch widths

G3.34 at the logarithmic grid times. When the batch removes at most
half of the population, the two-death constants also bound the drift
after dividing by the survivor fraction.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview.Growing
variable {d m n : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem abs_priorShift_le (M : Model d) (k : Width n) (j : ℕ) (q : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |priorShift M k j q f| ≤ exp (time k j) * |q - r (time k (j+1))| := by
  let a := r (time k (j+1))
  let A := M.mass ⁻¹' Ico (min q a) (max q a)
  have hm : M.prior.real A ≤ |q-a| := by
    unfold A
    rw [← map_measureReal_apply M.measurable_mass measurableSet_Ico, M.map_mass,
      measureReal_restrict_apply measurableSet_Ico]
    apply (measureReal_mono inter_subset_left (by simp)).trans
    rw [Real.volume_real_Ico, max_sub_min_eq_abs', max_eq_left (abs_nonneg _)]
  have hstrip := norm_setIntegral_le_of_norm_le_const (μ := M.prior) (s := A)
    (f := fun x => |f x|) (C := 1) (measure_lt_top _ _) (fun x _ => by simpa using hb x)
  rw [one_mul, Real.norm_eq_abs] at hstrip
  rw [priorShift, abs_mul, show (r (time k j))⁻¹ = exp (time k j) by simp [r, exp_neg],
    abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((abs_prior_cutTest_sub_le_strip M q a hf hb).trans
    ((le_abs_self _).trans (hstrip.trans hm))) (exp_pos _).le

def driftCoefficient (H : ℝ) := 3 * (1 + exp H + exp H ^ 2)

def scaledAtom (S : RefreshSchedule M) (k : Width n) (H : ℝ) (ω : Noise M k) :=
  sqrt (population n) * historicalAtomMaximum S k ⌈H / fraction k⌉₊ ω

theorem scaledAtom_nonneg (k : Width n) (H : ℝ) (ω : Noise M k) : 0 ≤ scaledAtom S k H ω :=
  mul_nonneg (sqrt_nonneg _) (historicalAtomMaximum_nonneg S _ _ _)

theorem index_le_ceil (k : Width n) (j : ℕ) {H : ℝ} (hj : time k j ≤ H) :
    j ≤ ⌈H / fraction k⌉₊ := by
  have h := (le_div_iff₀ (fraction_pos k)).mpr ((sequential_le_time k j).trans hj)
  exact_mod_cast h.trans (Nat.le_ceil _)

private theorem triple_survivor (k : Width n) (hk : fraction k ≤ 1/2) :
    1 ≤ 3 * (1 - fraction k) := by linarith only [hk]

theorem predictiveDrift_le (hrev : S.Reversible) (k : Width n) (hk : fraction k ≤ 1/2)
    (ω : Noise M k) (j : ℕ)
    {H : ℝ} (hj : time k j ≤ H) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) {R : ℝ}
    (hi : |centeredRecord S k ω j (cutTest M (threshold S k ω j)
      (refreshProduct M S.moves (threshold S k ω j) f))| ≤ R)
    (hc : strictCutError S k ω j ≤ R) :
    |predictiveDrift S k ω j f| ≤ driftCoefficient H * R + 3 * scaledAtom S k H ω := by
  let q := threshold S k ω j
  let a := r (time k (j+1))
  let P := refreshProduct M S.moves q f
  let s := sqrt (population n)
  let X := centeredRecord S k ω j (cutTest M q P)
  let D := predictiveDrift S k ω j f
  let T := boundary S k ω j P
  let L := priorShift M k j q f
  let A := scaledAtom S k H ω
  have hs : 0 ≤ s := sqrt_nonneg _
  have hR := (abs_nonneg _).trans hi
  have he := exp_le_exp.mpr hj
  have hgap : s * |q-a| ≤ R := (scaled_threshold_le S k ω j).trans hc
  have hgap₁ : |q-a| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ : q ∈ Icc (0:ℝ) 1 := threshold_mem S k ω j
    obtain ⟨h₃,h₄⟩ : a ∈ Icc (0:ℝ) 1 := r_time_mem k (j+1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hL : s * |L| ≤ exp H * R := by
    refine (mul_le_mul_of_nonneg_left (abs_priorShift_le M k j q hf hb) hs).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul he hgap (mul_nonneg hs (abs_nonneg _)) (exp_pos _).le
  have hT : s * |T| ≤ A := by
    have h := abs_boundary_le S k ω j (abs_refreshProduct_le M S.moves S.markov_moves q hb)
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_left (h.trans (recordMean_le_historicalAtomMaximum S k _ ω
      (index_le_ceil k j hj) q)) hs
  have hE : |(1-fraction k)*D - (X+s*(T+L))| ≤ exp H ^ 2 * R := by
    refine (drift_remainder S k ω j hrev hf hb).trans ?_
    rw [mul_one, div_eq_mul_inv, ← inv_pow, show (r (time k j))⁻¹ = exp (time k j)
      by simp [r, exp_neg], ← sq_abs, ← mul_assoc, mul_comm _ (exp _ ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le he 2)
      ((mul_le_mul_of_nonneg_left (show |q-a|^2 ≤ |q-a| by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) hgap₁) hs).trans hgap)
      (mul_nonneg hs (sq_nonneg _)) (sq_nonneg _)
  have hD : (1-fraction k)*|D| ≤ exp H ^ 2 * R + (R + (A + exp H * R)) := by
    rw [← abs_of_pos (sub_pos.mpr (fraction_lt_one k)), ← abs_mul]
    have ht := abs_sub_le ((1-fraction k)*D) (X+s*(T+L)) 0
    rw [sub_zero, sub_zero] at ht
    refine ht.trans (add_le_add hE ((abs_add_le ..).trans (add_le_add hi ?_)))
    rw [abs_mul, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (abs_add_le T L) hs).trans ?_
    rw [mul_add]
    exact add_le_add hT hL
  change |D| ≤ _
  have h := mul_le_mul_of_nonneg_right (triple_survivor k hk) (abs_nonneg D)
  unfold driftCoefficient
  change _ ≤ _ + 3*A
  linarith only [h,hD]

end ParticleReview.Growing
