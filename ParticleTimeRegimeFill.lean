module

public import ParticleTimeClosureDefs
public import ParticleFineExample

/-! # Tolerances below the population mesh realizing every time ratio

For k ≥ 0 the tolerance δ_N = exp(1 - N^k)/N has N δ_N = exp(1 - N^k) and
extra cutoff scale R_N = N^k on every row, so

  J_N = √N/(N R_N)^p = N^(1/2 - p(1+k)).

For k > 0 the tolerance is below the mesh. With k = 1/(2p) the exponent is
-p and J_N → 0 in every dimension. Above the critical dimension p < 1/2 and
k = γ/2, γ = 1/(2p) - 1, gives the exponent 1/4 - p/2 > 0 and J_N → ∞.
The finite positive ratios come from `fineTolerance`. -/

@[expose] public section
noncomputable section
open NestedSampling ParticleReview MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace ParticleReview.Shrinking.TimeClosure
variable {d : ℕ} (M : Model d)

/-- The tolerance exp(1 - N^k)/N. -/
def powerTolerance (k : ℝ) (n : ℕ) : ℝ :=
  Real.exp (1 - population n ^ k) / population n

theorem powerTolerance_pos (k : ℝ) (n : ℕ) : 0 < powerTolerance k n :=
  div_pos (Real.exp_pos _) (by unfold population; positivity)

/-- The tolerance on the population scale. -/
theorem population_mul_powerTolerance (k : ℝ) (n : ℕ) :
    population n * powerTolerance k n = Real.exp (1 - population n ^ k) := by
  have hn : population n ≠ 0 := ne_of_gt (by unfold population; positivity)
  unfold powerTolerance
  field_simp

theorem population_tendsto_atTop : Tendsto population atTop atTop :=
  tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop

/-- For k > 0 the tolerance is below the population mesh. -/
theorem powerTolerance_submesh {k : ℝ} (hk : 0 < k) :
    Tendsto (fun n => population n * powerTolerance k n) atTop (𝓝 0) := by
  have h := Real.tendsto_exp_atBot.comp (tendsto_atBot_add_const_left atTop (1:ℝ)
    (tendsto_neg_atTop_atBot.comp ((tendsto_rpow_atTop hk).comp population_tendsto_atTop)))
  refine h.congr fun n => ?_
  simp only [Function.comp_apply, population_mul_powerTolerance, sub_eq_add_neg]

/-- The extra cutoff scale is exactly N^k on every row. -/
theorem powerTolerance_scale {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    occupancyScale n (powerTolerance k n) = population n ^ k := by
  have hN : (1:ℝ) ≤ population n := by
    unfold population
    linarith only [(Nat.cast_nonneg n : (0:ℝ) ≤ n)]
  have h1 : 1 ≤ population n ^ k := Real.one_le_rpow hN hk
  rw [occupancyScale, population_mul_powerTolerance, one_div, Real.log_inv, Real.log_exp,
    max_eq_right (by linarith only [h1])]
  ring

/-- The time ratio is the explicit power N^(1/2 - p(1+k)) on every row. -/
theorem powerTolerance_ratio_eq {k : ℝ} (hk : 0 ≤ k) (n : ℕ) :
    occupancyTimeRatio M (powerTolerance k) n =
      population n ^ ((1:ℝ)/2 - peakExponent M * (1 + k)) := by
  have hN : 0 < population n := by unfold population; positivity
  have hmul : population n * population n ^ k = population n ^ (1 + k) := by
    rw [Real.rpow_add hN, Real.rpow_one]
  unfold occupancyTimeRatio
  rw [powerTolerance_scale hk, hmul, Real.sqrt_eq_rpow, ← Real.rpow_mul hN.le,
    ← Real.rpow_sub hN]
  congr 1
  ring

/-- The ratio vanishes when p(1+k) > 1/2. -/
theorem powerTolerance_ratio_zero {k : ℝ} (hk : 0 ≤ k)
    (h : (1:ℝ)/2 < peakExponent M * (1 + k)) :
    Tendsto (occupancyTimeRatio M (powerTolerance k)) atTop (𝓝 0) := by
  have hpos : 0 < peakExponent M * (1 + k) - 1/2 := sub_pos.mpr h
  refine ((tendsto_rpow_neg_atTop hpos).comp population_tendsto_atTop).congr fun n => ?_
  rw [Function.comp_apply, powerTolerance_ratio_eq M hk]
  congr 1
  ring

/-- The ratio diverges when p(1+k) < 1/2. -/
theorem powerTolerance_ratio_atTop {k : ℝ} (hk : 0 ≤ k)
    (h : peakExponent M * (1 + k) < (1:ℝ)/2) :
    Tendsto (occupancyTimeRatio M (powerTolerance k)) atTop atTop := by
  have hpos : 0 < (1:ℝ)/2 - peakExponent M * (1 + k) := sub_pos.mpr h
  refine ((tendsto_rpow_atTop hpos).comp population_tendsto_atTop).congr fun n => ?_
  rw [Function.comp_apply, powerTolerance_ratio_eq M hk]

/-- Below the mesh every finite ratio is realized above the critical
dimension, and the zero ratio in every dimension d ≥ 4b. -/
theorem fill_finite (M : Model d) (hdim : 4*M.b ≤ (d:ℝ)) (j : ℝ) (hj : 0 ≤ j)
    (hc : (d:ℝ) = 4*M.b → j = 0) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧
      Tendsto (fun n => population n * δ n) atTop (𝓝 0) ∧
      Tendsto (occupancyTimeRatio M δ) atTop (𝓝 j) := by
  have hp := peakExponent_pos M
  rcases hj.eq_or_lt with h0 | hjpos
  · subst h0
    have hk : 0 < 1 / (2 * peakExponent M) := by positivity
    refine ⟨powerTolerance (1 / (2 * peakExponent M)), powerTolerance_pos _,
      powerTolerance_submesh hk, powerTolerance_ratio_zero M hk.le ?_⟩
    have he : peakExponent M * (1 + 1 / (2 * peakExponent M)) = peakExponent M + 1/2 := by
      field_simp
    rw [he]
    linarith only [hp]
  · have hlt : 4*M.b < (d:ℝ) :=
      lt_of_le_of_ne hdim fun h => hjpos.ne' (hc h.symm)
    have hB : 0 < j ^ (-(1 / peakExponent M)) := Real.rpow_pos_of_pos hjpos _
    refine ⟨fineTolerance M (j ^ (-(1 / peakExponent M))), fineTolerance_pos M _,
      fineTolerance_submesh M hlt hB, ?_⟩
    have hval : ((j ^ (-(1 / peakExponent M))) ^ peakExponent M)⁻¹ = j := by
      rw [← Real.rpow_mul hjpos.le]
      have he : -(1 / peakExponent M) * peakExponent M = -1 := by
        field_simp
      rw [he, Real.rpow_neg_one, inv_inv]
    have h := fineTolerance_ratio M hlt hB
    rwa [hval] at h

/-- Above the critical dimension a tolerance below the mesh has diverging
ratio. -/
theorem fill_escape (M : Model d) (hdim : 4*M.b < (d:ℝ)) :
    ∃ δ : ℕ → ℝ, (∀ n, 0 < δ n) ∧
      Tendsto (fun n => population n * δ n) atTop (𝓝 0) ∧
      Tendsto (occupancyTimeRatio M δ) atTop atTop := by
  have hp := peakExponent_pos M
  have hlt := peakExponent_lt_half M hdim
  have hk : 0 < fineExponent M / 2 := half_pos (fineExponent_pos M hdim)
  refine ⟨powerTolerance (fineExponent M / 2), powerTolerance_pos _,
    powerTolerance_submesh hk, powerTolerance_ratio_atTop M hk.le ?_⟩
  have he : peakExponent M * (1 + fineExponent M / 2) = peakExponent M / 2 + 1/4 := by
    unfold fineExponent
    field_simp
    ring
  rw [he]
  linarith only [hlt]

end ParticleReview.Shrinking.TimeClosure
