module

public import ParticleAdaptiveRows
public import Mathlib.MeasureTheory.Function.LpSeminorm.LpNorm
import all FixedGridTimeModulus

/-! # Target A, step 4. Localization on a row-dependent exceptional set

Given a deterministic tolerance, keep the comparison variable fixed while
taking the population limit. On the exceptional event the fourth-moment
bound costs the fourth root of its probability, as in G5.29. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set Filter Topology
namespace ParticleReview

/-- A small row L² upper bound outside a vanishing exceptional event suffices
if the original variables have uniformly bounded fourth moments. -/
theorem adaptiveLocalization {d : ℕ} (M : Model d)
    (X : ∀ n, Noise M.toSamplerData n → ℝ)
    (hm : ∀ n, MemLp (X n) 4 (runLaw M.toSamplerData n))
    {C : ℝ} (hb : ∀ n, lpNorm (X n) 4 (runLaw M.toSamplerData n) ≤ C)
    (hloc : ∀ ε : ℝ, 0 < ε → ∃ Y : ∀ n, Noise M.toSamplerData n → ℝ,
      (∀ n, MemLp (Y n) 2 (runLaw M.toSamplerData n)) ∧
      (∀ᶠ n in atTop, lpNorm (Y n) 2 (runLaw M.toSamplerData n) ≤ ε) ∧
      Tendsto (fun n => (runLaw M.toSamplerData n).real {ω | |Y n ω| < |X n ω|})
        atTop (𝓝 0)) :
    Tendsto (fun n => lpNorm (X n) 2 (runLaw M.toSamplerData n)) atTop (𝓝 0) := by
  apply tendsto_order.mpr
  refine ⟨fun a ha => .of_forall fun _ => ha.trans_le lpNorm_nonneg, ?_⟩
  intro ε hε
  obtain ⟨Y,hY,hYb,hprob⟩ := hloc (ε/2) (half_pos hε)
  have hC := lpNorm_nonneg.trans (hb 0)
  let r := (ε/2)/(C+1)
  have hr : 0 < r := by unfold r; positivity
  filter_upwards [hYb, hprob.eventually_lt_const (show 0 < r^4 by positivity)] with n hy hp
  let μ := runLaw M.toSamplerData n
  let A := {ω | |Y n ω| < |X n ω|}
  let B := toMeasurable μ A
  have hB : MeasurableSet B := measurableSet_toMeasurable ..
  have hμ : μ B ≤ ENNReal.ofReal (r^4) := by
    unfold B
    rw [measure_toMeasurable, ← ENNReal.ofReal_toReal (measure_ne_top μ A)]
    exact ENNReal.ofReal_le_ofReal hp.le
  have hI : MemLp (B.indicator (X n)) 2 μ :=
    ((hm n).indicator hB.nullMeasurableSet).mono_exponent (by norm_num)
  have hd (ω) : ‖X n ω‖ ≤ ((fun x => ‖Y n x‖) + (fun x => ‖B.indicator (X n) x‖)) ω := by
    rw [Pi.add_apply]
    by_cases h : ω ∈ B
    · rw [indicator_of_mem h]
      exact le_add_of_nonneg_left (norm_nonneg _)
    · rw [indicator_of_notMem h,norm_zero,add_zero,Real.norm_eq_abs,Real.norm_eq_abs]
      exact not_lt.mp fun h' => h (subset_toMeasurable μ A h')
  refine (lpNorm_mono_real ((hY n).norm.add hI.norm) hd).trans_lt
    ((lpNorm_add_le (hY n).norm (by norm_num)).trans_lt ?_)
  rw [lpNorm_norm (hY n).aestronglyMeasurable,lpNorm_norm hI.aestronglyMeasurable]
  have hi := (lpNorm_indicator_two_le_four (hm n) hB hr.le hμ).trans
    (mul_le_mul_of_nonneg_right (hb n) hr.le)
  refine (add_le_add hy hi).trans_lt ?_
  have he : r * (C+1) = ε/2 := div_mul_cancel₀ _ (by positivity)
  linarith

end ParticleReview
