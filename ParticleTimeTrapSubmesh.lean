module

public import ParticleTimeTrapLimit
public import ParticleTimeTrapScale
public import ParticleFineLaw
public import ParticleOccupancyStopTimeLaw

/-! # A Gaussian time limit at the delay tolerance in every dimension

The extra occupancy scale R dominates exp(N⁴/4). Raising this bound
to any fixed positive peak exponent gives a denominator larger than
N² on sufficiently large rows. Thus the Gaussian contribution alone
survives in the weak limit, even above the critical dimension.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking

private theorem trapTolerance_scale {n : ℕ} (hn : 17 ≤ population n) :
    exp ((population n)^4/4) ≤ occupancyScale n (trapTolerance n) := by
  have hp : 0 < population n := by linarith only [hn]
  have h := (trapWait_large hn).trans
    (div_le_self (Nat.cast_nonneg _) (show 1 ≤ population n by linarith only [hn]))
  rw [occupancyScale_log n (trapTolerance_pos n),one_div,log_inv,trapTolerance,log_exp]
  refine le_trans ?_ (add_le_add le_rfl (le_max_right ..))
  linarith only [h,trapWait_dominates hn,log_le_sub_one_of_pos hp,hn]

variable {d : ℕ} (M : Model d) {t : ℕ → ℝ}

/-- This tolerance suppresses the peak term for any positive exponent. -/
theorem trapTolerance_ratio :
    Tendsto (occupancyTimeRatio M trapTolerance) atTop (𝓝 0) := by
  have hp := peakExponent_pos M
  refine squeeze_zero' (Eventually.of_forall fun n =>
    (occupancyTimeRatio_pos M trapTolerance n).le) ?_ (trap_population_atTop.const_div_atTop 1)
  filter_upwards [trap_population_atTop.eventually_ge_atTop 17,
    trap_population_atTop.eventually_ge_atTop (4 / peakExponent M)] with n hn hbig
  have hN : 1 ≤ population n := by linarith only [hn]
  have hpos := zero_lt_one.trans_le hN
  have hR := (trapTolerance_scale hn).trans
    (le_mul_of_one_le_left (occupancyScale_pos ..).le hN)
  have hs : (population n)^2 ≤ (population n * occupancyScale n (trapTolerance n))^peakExponent M := by
    refine le_trans ?_ (Real.rpow_le_rpow (exp_pos _).le hR hp.le)
    rw [← Real.exp_mul]
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hp).mp hbig)
      (by positivity : 0 ≤ (population n)^3)
    linarith only [hh,pow_le_pow_right₀ hN (by decide : 2 ≤ 3),
      add_one_le_exp ((population n)^4 / 4 * peakExponent M)]
  have hroot : sqrt (population n) ≤ population n :=
    sqrt_le_iff.mpr ⟨hpos.le,le_self_pow₀ hN (by decide)⟩
  calc
    _ ≤ sqrt (population n) / (population n)^2 :=
      div_le_div_of_nonneg_left (sqrt_nonneg _) (by positivity) hs
    _ ≤ population n / (population n)^2 := div_le_div_of_nonneg_right hroot (by positivity)
    _ = 1 / population n := by field_simp

theorem time_trap_submesh_law_of_rare
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = trapTolerance n * deadCentre M (t n))
    (hrare : ∀ᶠ n in atTop, exp (-(population n)^3 * 50) ≤
      (runLaw M.toSamplerData n).real {ω |
        exp ((population n)^4 / 4) ≤ firstHitTime M (trapTolerance n) n ω - t n}) :
    TendstoInDistribution (fun n ω => sqrt (population n) *
      (t n - firstHitTime M (trapTolerance n) n ω))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M / M.evidence^2).toNNReal) ∧
    ∀ q : ℝ, 0 < q → Tendsto (fun n => ⨅ a : ℝ,
      ∫⁻ ω, ENNReal.ofReal (|firstHitTime M (trapTolerance n) n ω - a| ^ q) ∂runLaw M.toSamplerData n)
      atTop (𝓝 ⊤) :=
  ⟨(submesh_time_of_ratio M trapTolerance_pos trapTolerance_submesh ht (trapTolerance_ratio M)).1,
    fun _ hq => time_trap_risk_uniform (runLaw M.toSamplerData)
      (fun n => measurable_firstHitTime M (trapTolerance n) n)
      (time_trap_typical M trapTolerance_pos (mesh_tolerance_zero trapTolerance_submesh) ht)
      hrare hq⟩

end ParticleReview.Shrinking
