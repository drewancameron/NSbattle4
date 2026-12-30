module

public import ParticleSectionLocal

/-! # The local record budget is negligible on the root-population scale

At logarithmic confidence the source term uses the cube of log N
divided by √N under two square roots. For the drift and overlap terms
we split each product at the fourth root of the population.
-/

@[expose] public section
noncomputable section
open NestedSampling Filter Topology
open Real (sqrt log exp)
namespace ParticleReview.Growing

private theorem pop_top : Tendsto population atTop atTop := by
  unfold population
  exact tendsto_atTop_add_const_right _ _ tendsto_natCast_atTop_atTop

private theorem pop_positive (n : ℕ) : 0 < population n := by unfold population; positivity

private theorem log_positive (n : ℕ) : 0 ≤ log (population n) :=
  Real.log_nonneg (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])

private theorem small_bounded_mul {f g : ℕ → ℝ} {K : ℝ}
    (hf : ∀ n, 0 ≤ f n) (hk : ∀ n, f n ≤ K) (hg : Tendsto g atTop (𝓝 0)) :
    Tendsto (fun n => f n * g n) atTop (𝓝 0) := by
  have h := hg.norm.const_mul K
  rw [norm_zero,mul_zero] at h
  refine squeeze_zero_norm (fun n => ?_) h
  rw [norm_mul,Real.norm_eq_abs,abs_of_nonneg (hf n)]
  exact mul_le_mul_of_nonneg_right (hk n) (norm_nonneg _)

private theorem log_root_small (p : ℕ) :
    Tendsto (fun n => log (population n)^p / sqrt (population n)) atTop (𝓝 0) := by
  have h := (isLittleO_log_rpow_rpow_atTop (p:ℝ) (by norm_num : (0:ℝ) < 1/2)
    ).tendsto_div_nhds_zero.comp pop_top
  simpa only [Function.comp_def,Real.rpow_natCast,Real.sqrt_eq_rpow] using h

private theorem log_fourth_small :
    Tendsto (fun n => log (population n) / sqrt (sqrt (population n))) atTop (𝓝 0) := by
  have h := (log_root_small 2).sqrt
  rw [Real.sqrt_zero] at h
  refine h.congr fun n => ?_
  rw [Real.sqrt_div (sq_nonneg _),Real.sqrt_sq (log_positive n)]

private theorem source_term_small {H M A : ℝ} (hH : 0 ≤ H) (hM : 0 ≤ M) (hA : 0 ≤ A) :
    Tendsto (fun n =>
      let N := population n
      let s := sqrt (M * log N / sqrt N)
      let a := A * log N
      (2 * sqrt ((1+2/(n+1:ℝ)*2)^(NestedSampling.completed n H) *
        (2*N*s+a) * a) + 4*a) / sqrt N) atTop (𝓝 0) := by
  let a (n : ℕ) := A * log (population n)
  let s (n : ℕ) := sqrt (M * log (population n) / sqrt (population n))
  have ha : Tendsto (fun n => a n / sqrt (population n)) atTop (𝓝 0) := by
    simpa only [a,mul_div_assoc,mul_zero,pow_one] using (log_root_small 1).const_mul A
  have hs : Tendsto (fun n => s n * a n) atTop (𝓝 0) := by
    have h := ((log_root_small 3).const_mul (M*A^2)).sqrt
    rw [mul_zero,Real.sqrt_zero] at h
    refine h.congr fun n => ?_
    have hl := log_positive n
    have hn := pop_positive n
    unfold s a
    rw [show M*A^2 * (log (population n)^3 / sqrt (population n)) =
      M * log (population n) / sqrt (population n) * (A * log (population n))^2 by ring,
      Real.sqrt_mul (by positivity), Real.sqrt_sq (by positivity)]
  have hg := (hs.const_mul 2).add (ha.pow 2)
  norm_num at hg
  have ht := small_bounded_mul (fun n => by positivity) (sectionBudget_factor_le hH) hg
  have h := (ht.sqrt.const_mul 2).add (ha.const_mul 4)
  simp only [Real.sqrt_zero,mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  have hn := pop_positive n
  have hl := log_positive n
  have hs' : 0 ≤ s n := Real.sqrt_nonneg _
  have ha' : 0 ≤ a n := mul_nonneg hA hl
  change _ = (2 * sqrt (_ * (2 * population n * s n + a n) * a n) + 4 * a n) /
    sqrt (population n)
  rw [add_div, mul_div_assoc 2, mul_div_assoc 4, ← Real.sqrt_div (by positivity),
    div_pow,Real.sq_sqrt hn.le]
  congr 3
  field_simp

private def stripWidth (n : ℕ) (C P : ℝ) :=
  (1 / population n)^2 +
    (3 * (C * (1+P * log (population n)) * sqrt (population n)) + 1) / population n

private theorem width_small (C P : ℝ) :
    Tendsto (fun n => stripWidth n C P * sqrt (sqrt (population n))) atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / sqrt (sqrt (population n))) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp (Real.tendsto_sqrt_atTop.comp pop_top)) _
  have h := ((hi.pow 7).add ((hi.add (log_fourth_small.const_mul P)).const_mul (3*C))).add
    (hi.pow 3)
  norm_num at h
  refine h.congr fun n => ?_
  have hn := pop_positive n
  have hs := Real.sqrt_pos.mpr hn
  have ht := Real.sqrt_pos.mpr hs
  let q := sqrt (sqrt (population n))
  have hq : 0 < q := ht
  have h₂ : sqrt (population n) = q^2 := (Real.sq_sqrt hs.le).symm
  have h₄ : population n = q^4 := by rw [show (4:ℕ) = 2*2 by rfl,pow_mul,← h₂,Real.sq_sqrt hn.le]
  change (q^7)⁻¹ + 3*C * (q⁻¹ + P * (log (population n)/q)) + (q^3)⁻¹ =
    stripWidth n C P * q
  unfold stripWidth
  rw [h₂,h₄]
  field_simp
  ring

private theorem drift_term_small {H : ℝ} (hH : 0 ≤ H) (C P : ℝ) :
    Tendsto (fun n =>
      let N := population n
      let k := NestedSampling.completed n H
      let B := sectionBudget n k (P * log N)
      k * ((1 + 5*B) / N + exp (2*H) * stripWidth n C P ^ 2) / sqrt N)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp pop_top) _
  have h := (hi.add ((sectionBudget_small hH P).const_mul 5)).add
    (((width_small C P).pow 2).const_mul (exp (2*H)))
  simp only [mul_zero,add_zero,zero_pow (by decide : (2:ℕ) ≠ 0)] at h
  have hb (n) : (NestedSampling.completed n H:ℝ) / population n ≤ H :=
    (div_le_iff₀' (pop_positive n)).mpr
      (Nat.floor_le (mul_nonneg (pop_positive n).le hH))
  refine (small_bounded_mul (fun n => div_nonneg (Nat.cast_nonneg _) (pop_positive n).le)
    hb h).congr fun n => ?_
  have hn := pop_positive n
  have hs := Real.sqrt_pos.mpr hn
  rw [mul_pow,Real.sq_sqrt hs.le]
  field_simp
  rw [Real.sq_sqrt hn.le]

private theorem overlap_term_small (H C M P : ℝ) (hM : 0 ≤ M) :
    Tendsto (fun n =>
      let N := population n
      let s := sqrt (M * log N / sqrt N)
      exp H * ((2 + 2 * N * exp H * stripWidth n C P) * s^2) / sqrt N)
      atTop (𝓝 0) := by
  have hi : Tendsto (fun n => 1 / sqrt (population n)) atTop (𝓝 0) :=
    Tendsto.const_div_atTop (Real.tendsto_sqrt_atTop.comp pop_top) _
  have h := ((((log_root_small 1).mul hi).const_mul (2*M)).add
    (((width_small C P).mul log_fourth_small).const_mul (2*exp H*M))).const_mul (exp H)
  simp only [pow_one,mul_zero,add_zero] at h
  refine h.congr fun n => ?_
  have hn := pop_positive n
  have hl := log_positive n
  have hs := Real.sqrt_pos.mpr hn
  have ht := Real.sqrt_pos.mpr hs
  dsimp only
  rw [Real.sq_sqrt (by positivity : 0 ≤ M * log (population n) / sqrt (population n))]
  field_simp
  rw [Real.sq_sqrt hn.le]
  ring

/-- Polynomial confidence and logarithmic sparse mass give an error
smaller than the root-population scale, uniformly in the time index. -/
theorem localBudget_small {H : ℝ} (hH : 0 ≤ H) (C M P A : ℝ)
    (hM : 0 ≤ M) (_hP : 0 ≤ P) (hA : 0 ≤ A) :
    Tendsto (fun n => localBudget n H C
      (sqrt (M * log (population n) / sqrt (population n))) (P * log (population n))
      (A * log (population n)) / sqrt (population n)) atTop (𝓝 0) := by
  have h := (((source_term_small hH hM hA).add (drift_term_small hH C P)).add
    (overlap_term_small H C M P hM)).mul_const (exp (5*H))
  simp only [add_zero,zero_mul] at h
  refine h.congr fun n => ?_
  unfold localBudget stripWidth
  dsimp only
  rw [mul_div_right_comm _ (exp _)]
  simp only [add_div]

end ParticleReview.Growing
