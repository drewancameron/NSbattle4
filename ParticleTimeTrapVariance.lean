module

public import ParticleTimeTrapRisk
public import Mathlib.Probability.Moments.Variance

/-! # Divergence of actual moments on rows with finite moments

A bound uniform over centers applies in particular to the row
expectation. Finite moments allow the nonnegative integral to be
converted to the real variance or the real absolute moment.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology
namespace ParticleReview.Shrinking
variable {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)] (P : ∀ n, Measure (Ω n))
  [∀ n, IsProbabilityMeasure (P n)] {X : ∀ n, Ω n → ℝ}

theorem time_trap_variance (hX : ∀ n, MemLp (X n) 2 (P n))
    (h : Tendsto (fun n => ⨅ a : ℝ, ∫⁻ ω, ENNReal.ofReal (|X n ω - a| ^ (2:ℝ)) ∂P n)
      atTop (𝓝 ⊤)) :
    Tendsto (fun n => variance (X n) (P n)) atTop atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  refine tendsto_nhds_top_mono' h fun n => ?_
  rw [ofReal_variance (hX n),evariance_eq_lintegral_ofReal]
  simp only [Real.rpow_two,sq_abs]
  exact iInf_le _ (∫ ω, X n ω ∂P n)

theorem time_trap_moment {q : ℕ} (hq : 0 < q) (hX : ∀ n, MemLp (X n) q (P n))
    (h : Tendsto (fun n => ⨅ a : ℝ, ∫⁻ ω, ENNReal.ofReal (|X n ω - a| ^ (q:ℝ)) ∂P n)
      atTop (𝓝 ⊤)) (a : ℕ → ℝ) :
    Tendsto (fun n => ∫ ω, |X n ω - a n| ^ q ∂P n) atTop atTop := by
  apply ENNReal.tendsto_ofReal_nhds_top.mp
  refine tendsto_nhds_top_mono' h fun n => ?_
  have hi : Integrable (fun ω => |X n ω - a n| ^ q) (P n) := by
    simpa only [Pi.sub_apply,Real.norm_eq_abs] using
      ((hX n).sub (memLp_const (a n))).integrable_norm_pow hq.ne'
  rw [ofReal_integral_eq_lintegral_ofReal hi (ae_of_all _ fun ω => pow_nonneg (abs_nonneg _) _)]
  simp only [Real.rpow_natCast]
  exact iInf_le _ (a n)

end ParticleReview.Shrinking
