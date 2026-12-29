module

public import ParticleLateStopSlow
public import ParticleBandBase
public import StoppingPath
import Mathlib.Analysis.Calculus.DSlope

/-! # From the exponential time gap to the time gap at the strict hit

Write Δ = t - K/N for the exact fluid crossing minus the first strict
uncapped hit time and ℓ for the likelihood at the crossing rank. A
centred Gaussian limit for ℓ a (exp Δ - 1) transfers to a Δ for any
deterministic scale a. The proof uses consistency of Δ, the limit ℓ → 1
and the continuous reciprocal slope of the exponential at zero. No
assumption is placed on the scale and the likelihood at the crossing
rank need not be nonzero on every row.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

/-- The reciprocal of the divided difference of the exponential at zero,
equal to x / (exp x - 1) away from zero and to one at zero. -/
private def expSlopeInv (x : ℝ) : ℝ := (dslope Real.exp 0 x)⁻¹

private theorem expSlope_ne_zero (x : ℝ) : dslope Real.exp 0 x ≠ 0 := by
  rcases eq_or_ne x 0 with rfl | hx
  · rw [dslope_same, Real.deriv_exp, Real.exp_zero]
    exact one_ne_zero
  · rw [dslope_of_ne _ hx, slope_def_field, Real.exp_zero, sub_zero]
    exact div_ne_zero (sub_ne_zero.mpr fun h => hx (by simpa using h)) hx

private theorem continuous_expSlopeInv : Continuous expSlopeInv := by
  have hc : Continuous (dslope Real.exp 0) := continuous_iff_continuousAt.mpr fun x => by
    rcases eq_or_ne x 0 with rfl | hx
    · exact continuousAt_dslope_same.mpr Real.differentiableAt_exp
    · exact (continuousAt_dslope_of_ne hx).mpr Real.continuous_exp.continuousAt
  exact hc.inv₀ expSlope_ne_zero

private theorem expSlopeInv_zero : expSlopeInv 0 = 1 := by
  rw [expSlopeInv, dslope_same, Real.deriv_exp, Real.exp_zero, inv_one]

private theorem expSlopeInv_mul (x : ℝ) : (Real.exp x - 1) * expSlopeInv x = x := by
  have h := sub_smul_dslope Real.exp 0 x
  rw [smul_eq_mul, sub_zero, Real.exp_zero] at h
  rw [expSlopeInv, ← h, mul_inv_cancel_right₀ (expSlope_ne_zero x)]

private theorem band_row_constant {u : ℕ → ℝ} {c : ℝ} (h : Tendsto u atTop (𝓝 c))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n { _ω | ε ≤ |u n - c| }) atTop (𝓝 0) := by
  refine tendsto_const_nhds.congr' ?_
  filter_upwards [Metric.tendsto_nhds.mp h ε he] with n hn
  rw [Real.dist_eq] at hn
  simp [hn.not_ge]

/-- The likelihood at the exact crossing rank tends to its peak value. -/
theorem band_likelihood_one (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    Tendsto (fun n => M.likelihoodMass (r (t n))) atTop (𝓝 1) := by
  have h := (M.continuous_likelihoodMass.tendsto 0).comp (band_rank_zero M hδ hd ht)
  rw [likelihoodMass_zero] at h
  exact h

/-- The first strict uncapped hit time is consistent for the exact fluid
crossing at every shrinking tolerance. -/
theorem time_gap_consistent (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (ε : ℝ) (he : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |t n - firstHitTime M (δ n) n ω|}) atTop (𝓝 0) := by
  have hp := peakExponent_pos M
  have h := shrinking_time_power M (β := min (1/4) (peakExponent M / 2))
    (lt_min (by norm_num) (half_pos hp)) ((min_le_left _ _).trans_lt (by norm_num))
    ((min_le_right _ _).trans_lt (half_lt_self hp)) hδ hd ht ε he
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds h (fun _ => bot_le)
  intro n
  apply measure_mono
  intro ω hω
  have hN : (1:ℝ) ≤ population n := by
    unfold population
    linarith [Nat.cast_nonneg (α := ℝ) n]
  exact (show ε ≤ |t n - firstHitTime M (δ n) n ω| from hω).trans
    (le_mul_of_one_le_left (abs_nonneg _)
      (Real.one_le_rpow hN (le_min (by norm_num) (half_pos hp).le)))

/-- Slutsky step of the time reduction. A centred Gaussian limit for
ℓ(r) a (exp(t - K/N) - 1) at the exact crossing gives the same limit for
a (t - K/N). The scale a is an arbitrary deterministic sequence. -/
theorem time_band_delta (M : Model d) {δ t : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n))
    (a : ℕ → ℝ) {V : ℝ}
    (hlaw : TendstoInDistribution (fun n ω => M.likelihoodMass (r (t n)) * a n *
      (Real.exp (t n - firstHitTime M (δ n) n ω) - 1)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal)) :
    TendstoInDistribution (fun n ω => a n * (t n - firstHitTime M (δ n) n ω)) atTop id
      (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  have hl := band_likelihood_one M hδ hd ht
  have hm (n : ℕ) : Measurable fun ω : Noise M.toSamplerData n =>
      t n - firstHitTime M (δ n) n ω :=
    measurable_const.sub (measurable_firstHitTime M (δ n) n)
  -- Remove the exponential slope.
  have h1 := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2) (c := 1)
    (Y := fun n ω => expSlopeInv (t n - firstHitTime M (δ n) n ω)) (by fun_prop) hlaw
    (fun n => continuous_expSlopeInv.measurable.comp (hm n)) (by
      intro ε hε
      obtain ⟨b, hb, hbd⟩ := Metric.continuousAt_iff.mp
        (continuous_expSlopeInv.continuousAt (x := 0)) ε hε
      apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
        (time_gap_consistent M hδ hd ht b hb) (fun _ => bot_le)
      intro n
      apply measure_mono
      intro ω hω
      change ε ≤ |expSlopeInv (t n - firstHitTime M (δ n) n ω) - 1| at hω
      change b ≤ |t n - firstHitTime M (δ n) n ω|
      contrapose! hω
      have h2 := hbd (x := t n - firstHitTime M (δ n) n ω)
        (by rw [Real.dist_eq, sub_zero]; exact hω)
      rwa [Real.dist_eq, expSlopeInv_zero] at h2)
  -- Remove the likelihood at the crossing rank.
  have h2 := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * p.2) (c := 1)
    (Y := fun n _ => (M.likelihoodMass (r (t n)))⁻¹) (by fun_prop) h1
    (fun _ => measurable_const)
    (band_row_constant M (by simpa using hl.inv₀ one_ne_zero))
  -- Rows on which the likelihood at the crossing rank vanishes are eventually absent.
  have h3 := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 + p.2) (c := 0)
    (Y := fun n ω => a n * (t n - firstHitTime M (δ n) n ω) *
      (1 - M.likelihoodMass (r (t n)) * (M.likelihoodMass (r (t n)))⁻¹)) (by fun_prop) h2
    (fun n => ((hm n).const_mul (a n)).mul_const _) (by
      intro ε hε
      refine tendsto_const_nhds.congr' ?_
      filter_upwards [hl.eventually_ne one_ne_zero] with n hn
      simp [mul_inv_cancel₀ hn, hε.not_ge])
  refine h3.congr (fun n => ae_of_all _ fun ω => ?_) (ae_of_all _ fun x => ?_)
  · have hk := expSlopeInv_mul (t n - firstHitTime M (δ n) n ω)
    change M.likelihoodMass (r (t n)) * a n *
          (Real.exp (t n - firstHitTime M (δ n) n ω) - 1) *
          expSlopeInv (t n - firstHitTime M (δ n) n ω) * (M.likelihoodMass (r (t n)))⁻¹ +
        a n * (t n - firstHitTime M (δ n) n ω) *
          (1 - M.likelihoodMass (r (t n)) * (M.likelihoodMass (r (t n)))⁻¹) =
      a n * (t n - firstHitTime M (δ n) n ω)
    linear_combination (M.likelihoodMass (r (t n)) * a n * (M.likelihoodMass (r (t n)))⁻¹) * hk
  · change id x * 1 * 1 + 0 = id x
    ring

end ParticleReview.Shrinking
