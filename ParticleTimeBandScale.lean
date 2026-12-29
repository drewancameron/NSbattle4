module

public import ParticleBandShared
public import ParticleLateStopRemainder

/-! # The time scale at the strict hit in terms of the cutoff band

At the exact fluid crossing rank `a = r t`, the stopping time error on the
scale `√N a^(1/2-p)` splits into a band term, the normalized remainder and
a residual. The coefficient of the remainder survives only at `p = 1/2`.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ}

/-- Scale for the stopping time at crossing rank `a` and exponent `p`. -/
def timeBandScale (p a : ℝ) (n : ℕ) : ℝ := sqrt (population n) * a^((1:ℝ)/2-p)

/-- Coefficient of the root-population remainder error on the time scale. -/
def timeBandCoeff (p a δ : ℝ) : ℝ := (δ/(1+δ)/a) * a^((1:ℝ)/2-p)

private theorem time_band_algebra {l s A B sa a q c X Y R : ℝ} (hs : s ≠ 0) (hsa : sa ≠ 0)
    (ha : sa * sa = a) (hAB : A * B = sa) (he : c * X = l * (q - a) + B * (Y + R)) :
    l * (s * A) * (q / a - 1) = -Y / (sa / s) + (c / a * A) * (s * X) - R / (sa / s) := by
  subst ha
  have h1 : l * (q - sa * sa) = c * X - B * (Y + R) := by linarith
  calc l * (s * A) * (q / (sa * sa) - 1)
      = s * A * (l * (q - sa * sa)) / (sa * sa) := by field_simp
    _ = s * A * (c * X - B * (Y + R)) / (sa * sa) := by rw [h1]
    _ = (c / (sa * sa) * A) * (s * X) - s * (A * B) * (Y + R) / (sa * sa) := by ring
    _ = -Y / (sa / s) + (c / (sa * sa) * A) * (s * X) - R / (sa / s) := by
      rw [hAB]
      field_simp
      ring

/-- Exact decomposition of the scaled stopping time error on one stream. -/
theorem time_band_scale (M : Model d) (δ t : ℕ → ℝ) (p : ℝ) (n : ℕ)
    (ω : Noise M.toSamplerData n) {Y R : ℝ}
    (he : δ n / (1 + δ n) * (normalizedRemainder M δ n ω - M.evidence) =
      M.likelihoodMass (r (t n)) *
        (remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) - r (t n)) +
      (r (t n))^p * (Y + R)) :
    M.likelihoodMass (r (t n)) * timeBandScale p (r (t n)) n *
        (Real.exp (t n - firstHitTime M (δ n) n ω) - 1) =
      -Y / bandWidth n (t n) +
        timeBandCoeff p (r (t n)) (δ n) *
          (sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)) -
        R / bandWidth n (t n) := by
  have ha : 0 < r (t n) := Real.exp_pos _
  have hN : 0 < population n := by unfold population; positivity
  have hq : Real.exp (t n - firstHitTime M (δ n) n ω) =
      remainingWeight n (stopIndex M.toSamplerData n ω (δ n)) / r (t n) := by
    rw [remainingWeight, r, ← Real.exp_sub, firstHitTime, population]
    congr 1
    ring
  have hw : bandWidth n (t n) = sqrt (r (t n)) / sqrt (population n) := by
    rw [bandWidth, Real.sqrt_div ha.le]
  have hAB : (r (t n))^((1:ℝ)/2-p) * (r (t n))^p = sqrt (r (t n)) := by
    rw [← Real.rpow_add ha, Real.sqrt_eq_rpow]
    congr 1
    ring
  rw [hq, hw, mul_assoc]
  unfold timeBandScale timeBandCoeff
  rw [← mul_assoc]
  exact time_band_algebra (Real.sqrt_ne_zero'.mpr hN) (Real.sqrt_ne_zero'.mpr ha)
    (Real.mul_self_sqrt ha.le) hAB he

/-- The remainder coefficient tends to `1/Z` at `p = 1/2` and vanishes below it. -/
theorem time_band_coeff (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    {p : ℝ} (hp : p ≤ 1/2) :
    Tendsto (fun n => timeBandCoeff p (r (t n)) (δ n)) atTop
      (𝓝 (if p = 1/2 then 1/M.evidence else 0)) := by
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have h1 : Tendsto (fun n => δ n / r (t n)) atTop (𝓝 (1/M.evidence)) := by
    simpa only [one_div, inv_div] using (band_rank_ratio M hδ hd ht).inv₀ hz.ne'
  have h2 : Tendsto (fun n => 1 + δ n) atTop (𝓝 1) := by
    simpa only [add_zero] using hd.const_add 1
  have h3 : Tendsto (fun n => δ n / (1 + δ n) / r (t n)) atTop (𝓝 (1/M.evidence)) := by
    have h := h1.div h2 one_ne_zero
    rw [div_one] at h
    exact h.congr fun n => by
      simp only [Pi.div_apply]
      ring
  unfold timeBandCoeff
  split_ifs with hp2
  · subst hp2
    simpa only [sub_self, Real.rpow_zero, mul_one] using h3
  · have hlt : 0 < (1:ℝ)/2 - p := sub_pos.mpr (lt_of_le_of_ne hp hp2)
    have h4 := (band_rank_zero M hδ hd ht).rpow_const (Or.inr hlt.le)
    rw [Real.zero_rpow hlt.ne'] at h4
    simpa only [mul_zero] using h3.mul h4

end ParticleReview.Shrinking
