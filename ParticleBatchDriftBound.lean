module

public import ParticleBatchDrift
public import ParticleBatchBinBound
public import RefreshOrbit

/-! # A uniform one-step estimate for the two-death recursion

G3.34 on the batch clock. The cost of dividing by the survivor
fraction is at most three, including the first population N = 3.
-/

@[expose] public section
noncomputable section
open MeasureTheory NestedSampling Set Real
namespace ParticleReview.Batch
variable {d m : ℕ} {M : Model d} (S : RefreshSchedule M)

theorem abs_priorShift_le (M : Model d) (n j : ℕ) (q : ℝ)
    {f : Point d → ℝ} (hf : Measurable f) (hb : ∀ x, |f x| ≤ 1) :
    |priorShift M n j q f| ≤ exp (time n j) * |q - r (time n (j+1))| := by
  let a := r (time n (j+1))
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
  rw [priorShift, abs_mul, show (r (time n j))⁻¹ = exp (time n j) by simp [r, exp_neg],
    abs_of_pos (exp_pos _)]
  exact mul_le_mul_of_nonneg_left ((abs_prior_cutTest_sub_le_strip M q a hf hb).trans
    ((le_abs_self _).trans (hstrip.trans hm))) (exp_pos _).le

def driftCoefficient (H : ℝ) := 3 * (1 + exp H + exp H ^ 2)

def scaledAtom (S : RefreshSchedule M) (n : ℕ) (H : ℝ) (ω : Noise M n) :=
  sqrt (population (n+1)) * historicalAtomMaximum S n ⌈population (n+1)*H⌉₊ ω

theorem scaledAtom_nonneg (n : ℕ) (H : ℝ) (ω : Noise M n) : 0 ≤ scaledAtom S n H ω :=
  mul_nonneg (sqrt_nonneg _) (historicalAtomMaximum_nonneg S _ _ _)

theorem index_le_ceil (n j : ℕ) {H : ℝ} (hj : time n j ≤ H) :
    j ≤ ⌈population (n+1)*H⌉₊ := by
  have hN : 0 < population (n+1) := by unfold population; positivity
  have h := (sequential_le_time n j).trans hj
  rw [fraction, ← mul_div_assoc, div_le_iff₀ hN] at h
  exact_mod_cast (show (j:ℝ) ≤ ↑⌈population (n+1)*H⌉₊ from
    le_trans (by linarith only [h,Nat.cast_nonneg (α := ℝ) j]) (Nat.le_ceil _))

private theorem triple_survivor (n : ℕ) : 1 ≤ 3 * (1 - fraction n) := by
  rw [survivor_fraction, ← mul_div_assoc, one_le_div (by unfold population; positivity)]
  unfold population
  push_cast
  linarith [Nat.cast_nonneg (α := ℝ) n]

theorem predictiveDrift_le (hrev : S.Reversible) (n : ℕ) (ω : Noise M n) (j : ℕ)
    {H : ℝ} (hj : time n j ≤ H) {f : Point d → ℝ} (hf : Measurable f)
    (hb : ∀ x, |f x| ≤ 1) {R : ℝ}
    (hi : |centeredRecord S n ω j (cutTest M (threshold S n ω j)
      (refreshProduct M S.moves (threshold S n ω j) f))| ≤ R)
    (hc : strictCutError S n ω j ≤ R) :
    |predictiveDrift S n ω j f| ≤ driftCoefficient H * R + 3 * scaledAtom S n H ω := by
  let q := threshold S n ω j
  let a := r (time n (j+1))
  let P := refreshProduct M S.moves q f
  let s := sqrt (population (n+1))
  let X := centeredRecord S n ω j (cutTest M q P)
  let D := predictiveDrift S n ω j f
  let T := boundary S n ω j P
  let L := priorShift M n j q f
  let A := scaledAtom S n H ω
  have hs : 0 ≤ s := sqrt_nonneg _
  have hR := (abs_nonneg _).trans hi
  have he := exp_le_exp.mpr hj
  have hgap : s * |q-a| ≤ R := (scaled_threshold_le S n ω j).trans hc
  have hgap₁ : |q-a| ≤ 1 := by
    obtain ⟨h₁,h₂⟩ : q ∈ Icc (0:ℝ) 1 := threshold_mem S n ω j
    obtain ⟨h₃,h₄⟩ : a ∈ Icc (0:ℝ) 1 := r_time_mem n (j+1)
    exact abs_le.mpr ⟨by linarith,by linarith⟩
  have hL : s * |L| ≤ exp H * R := by
    refine (mul_le_mul_of_nonneg_left (abs_priorShift_le M n j q hf hb) hs).trans ?_
    rw [mul_left_comm]
    exact mul_le_mul he hgap (mul_nonneg hs (abs_nonneg _)) (exp_pos _).le
  have hT : s * |T| ≤ A := by
    have h := abs_boundary_le S n ω j (abs_refreshProduct_le M S.moves S.markov_moves q hb)
    rw [mul_one] at h
    exact mul_le_mul_of_nonneg_left (h.trans (recordMean_le_historicalAtomMaximum S n _ ω
      (index_le_ceil n j hj) q)) hs
  have hE : |(1-fraction n)*D - (X+s*(T+L))| ≤ exp H ^ 2 * R := by
    refine (drift_remainder S n ω j hrev hf hb).trans ?_
    rw [mul_one, div_eq_mul_inv, ← inv_pow, show (r (time n j))⁻¹ = exp (time n j)
      by simp [r, exp_neg], ← sq_abs, ← mul_assoc, mul_comm _ (exp _ ^ 2)]
    exact mul_le_mul (pow_le_pow_left₀ (exp_pos _).le he 2)
      ((mul_le_mul_of_nonneg_left (show |q-a|^2 ≤ |q-a| by rw [sq]; exact mul_le_of_le_one_right (abs_nonneg _) hgap₁) hs).trans hgap)
      (mul_nonneg hs (sq_nonneg _)) (sq_nonneg _)
  have hD : (1-fraction n)*|D| ≤ exp H ^ 2 * R + (R + (A + exp H * R)) := by
    rw [← abs_of_pos (sub_pos.mpr (fraction_lt_one n)), ← abs_mul]
    have ht := abs_sub_le ((1-fraction n)*D) (X+s*(T+L)) 0
    rw [sub_zero, sub_zero] at ht
    refine ht.trans (add_le_add hE ((abs_add_le ..).trans (add_le_add hi ?_)))
    rw [abs_mul, abs_of_nonneg hs]
    refine (mul_le_mul_of_nonneg_left (abs_add_le T L) hs).trans ?_
    rw [mul_add]
    exact add_le_add hT hL
  change |D| ≤ _
  have h := mul_le_mul_of_nonneg_right (triple_survivor n) (abs_nonneg D)
  unfold driftCoefficient
  change _ ≤ _ + 3*A
  linarith only [h,hD]

end ParticleReview.Batch
