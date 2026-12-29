module

public import Challenge
import Mathlib.Analysis.SpecialFunctions.Pow.Real
import Mathlib.Tactic.Positivity
import Mathlib.Tactic.Ring

/-! # Divergence of absolute moments uniformly over deterministic centers

A typical interval and a rare large delay are far apart. At least one
of them forces a large error from any chosen center. The result uses
the nonnegative integral so it applies also to infinite moments.
-/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter Topology Real NestedSampling
open scoped ENNReal
namespace ParticleReview.Shrinking

private theorem time_trap_risk_row {E : Type*} [MeasurableSpace E] (μ : Measure E)
    [IsProbabilityMeasure μ] {Y : E → ℝ} {t D p q : ℝ} (hm : Measurable Y)
    (ht : 1/2 ≤ μ.real {ω | |Y ω - t| ≤ 1}) (hr : p ≤ μ.real {ω | D ≤ Y ω - t})
    (hD : 4 ≤ D) (hp : p ≤ 1/2) (hq : 0 < q) (a : ℝ) :
    ENNReal.ofReal ((D/4)^q * p) ≤ ∫⁻ ω, ENNReal.ofReal (|Y ω - a| ^ q) ∂μ := by
  let A := {ω | D/4 ≤ |Y ω - a|}
  have hA : MeasurableSet A := measurableSet_le measurable_const (continuous_abs.measurable.comp (hm.sub_const a))
  have he : p ≤ μ.real A := by
    rcases le_total |a-t| (D/2) with h|h
    · refine hr.trans (measureReal_mono ?_)
      intro ω hω
      change D ≤ Y ω - t at hω
      change D/4 ≤ |Y ω - a|
      linarith only [hD,h,hω,le_abs_self (Y ω - t),abs_sub_le (Y ω) a t]
    · refine (hp.trans ht).trans (measureReal_mono ?_)
      intro ω hω
      change |Y ω - t| ≤ 1 at hω
      change D/4 ≤ |Y ω - a|
      have hh := abs_sub_le a (Y ω) t
      rw [abs_sub_comm a (Y ω)] at hh
      linarith only [hD,h,hω,hh]
  have hd : 0 < D/4 := by linarith only [hD]
  rw [ENNReal.ofReal_mul (Real.rpow_pos_of_pos hd q).le]
  refine (mul_le_mul_right (ENNReal.ofReal_le_ofReal he) _).trans ?_
  rw [ofReal_measureReal,← lintegral_indicator_const hA]
  apply lintegral_mono
  intro ω
  by_cases hω : ω ∈ A
  · rw [indicator_of_mem hω]
    exact ENNReal.ofReal_le_ofReal (Real.rpow_le_rpow hd.le hω hq.le)
  rw [indicator_of_notMem hω]
  exact bot_le

private theorem time_trap_risk_growth {q : ℝ} (hq : 0 < q) :
    Tendsto (fun n => ENNReal.ofReal ((exp ((population n)^4 / 4) / 4)^q *
      exp (-(population n)^3 * 50))) atTop (𝓝 ⊤) := by
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have h3 : Tendsto (fun n => (population n)^3) atTop atTop :=
    (tendsto_pow_atTop (by decide : (3:ℕ) ≠ 0)).comp hN
  have h : Tendsto (fun n => (population n)^4/4*q + -(population n)^3*50)
      atTop atTop := by
    apply tendsto_atTop_mono' _ _ h3
    filter_upwards [hN.eventually_ge_atTop (204/q)] with n hn
    have hh := mul_le_mul_of_nonneg_left ((div_le_iff₀ hq).mp hn)
      (by unfold population; positivity : 0 ≤ (population n)^3)
    linarith only [hh]
  apply ENNReal.tendsto_ofReal_nhds_top.mpr
  refine ((tendsto_exp_atTop.comp h).atTop_div_const (by positivity : 0 < (4:ℝ)^q)).congr ?_
  intro n
  rw [Function.comp_apply,Real.div_rpow (exp_pos _).le (by norm_num),← Real.exp_mul,
    Real.exp_add]
  ring

variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ} {t : ℕ → ℝ}
  (hm : ∀ n, Measurable (X n))
  (htyp : ∀ᶠ n in atTop, 1/2 ≤ (P n).real {ω | |X n ω - t n| ≤ 1})
  (hrare : ∀ᶠ n in atTop, exp (-(population n)^3 * 50) ≤
    (P n).real {ω | exp ((population n)^4 / 4) ≤ X n ω - t n})
  {q : ℝ} (hq : 0 < q)

include hm htyp hrare hq

/-- The best deterministic center on each row still gives divergent
risk at every positive power, including the quadratic loss. -/
theorem time_trap_risk_uniform :
    Tendsto (fun n => ⨅ a : ℝ, ∫⁻ ω, ENNReal.ofReal (|X n ω - a| ^ q) ∂P n)
      atTop (𝓝 ⊤) := by
  refine tendsto_nhds_top_mono (time_trap_risk_growth hq) ?_
  filter_upwards [htyp,hrare] with n ht hr
  have hN : 1 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
  have hD : 4 ≤ exp ((population n)^4 / 4) := by
    have hn : 2 ≤ population n := by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n]
    linarith only [pow_le_pow_left₀ zero_le_two hn 4,add_one_le_exp ((population n)^4/4)]
  have hp : exp (-(population n)^3 * 50) ≤ 1/2 := by
    rw [neg_mul,exp_neg,inv_eq_one_div]
    apply one_div_le_one_div_of_le two_pos
    linarith only [one_le_pow₀ hN (n := 3),add_one_le_exp ((population n)^3 * 50)]
  exact le_iInf (time_trap_risk_row (P n) (hm n) ht hr hD hp hq)

/-- In particular the center may be the exact deterministic crossing. -/
theorem time_trap_risk (a : ℕ → ℝ) :
    Tendsto (fun n => ∫⁻ ω, ENNReal.ofReal (|X n ω - a n| ^ q) ∂P n)
      atTop (𝓝 ⊤) :=
  tendsto_nhds_top_mono' (time_trap_risk_uniform P hm htyp hrare hq) fun n => iInf_le _ (a n)

end ParticleReview.Shrinking
