module

public import ParticleMatrixGrowth
import Mathlib.Analysis.SpecificLimits.Basic

/-! # The attempt count can be fixed before varying the level

The parameter n here denotes T−1, independently of any population
index. For each spectral band the same one-step constants work
for all attempt counts. Take the limit in the attempt count last. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C δ ε : ℝ} {B : ℝ → Matrix (Fin d) (Fin d) ℝ}

theorem matrixScaleBounds_attempts (h : MatrixScaleBounds M c C δ ε) (n : ℕ) :
    MatrixScaleBounds (scaleAttempts M n) c C δ ε := h

def matrixScaleRatio (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (n : ℕ) (b : ℝ) := matrixGaussianVariance (scaleAttempts M n) B b / b

/-- Each sufficiently large fixed attempt count gives linear growth in b
with a strictly positive penalty, bounded above and below explicitly. -/
theorem matrixGaussian_eventually (hc : 0 < c) (hcC : c ≤ C)
    (hB : Measurable B) (hb : MatrixScaleBand B c C) :
    ∃ δ ε, MatrixScaleBounds M c C δ ε ∧ ∀ᶠ n : ℕ in atTop,
      1 < 1/(1-2*δ^(n+1)) ∧
      1/(1-2*δ^(n+1)) ≤ liminf (matrixScaleRatio M B n) atTop ∧
      liminf (matrixScaleRatio M B n) atTop ≤ limsup (matrixScaleRatio M B n) atTop ∧
      limsup (matrixScaleRatio M B n) atTop ≤ 1/(1-2*(1-ε)^(n+1)) := by
  obtain ⟨δ,ε,h⟩ := matrixScaleBounds_exists M hc hcC
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr h.2.1.2.le) (sub_lt_self 1 h.2.1.1)).comp (tendsto_add_atTop_nat 1)
  refine ⟨δ,ε,h,?_⟩
  filter_upwards [hp.eventually (gt_mem_nhds (show (0:ℝ) < 1/2 by norm_num))] with n hn
  exact matrixGaussian_growth _ hc hB hb (matrixScaleBounds_attempts M h n) hn

/-- Both asymptotic ratios converge to one as T tends to infinity.
No existence of a b-limit for any particular T is required. -/
theorem matrixGaussian_ideal (hc : 0 < c) (hcC : c ≤ C)
    (hB : Measurable B) (hb : MatrixScaleBand B c C) :
    Tendsto (fun n => liminf (matrixScaleRatio M B n) atTop) atTop (𝓝 1) ∧
    Tendsto (fun n => limsup (matrixScaleRatio M B n) atTop) atTop (𝓝 1) := by
  obtain ⟨δ,ε,h,he⟩ := matrixGaussian_eventually M hc hcC hB hb
  have hp := (tendsto_pow_atTop_nhds_zero_of_lt_one
    (sub_nonneg.mpr h.2.1.2.le) (sub_lt_self 1 h.2.1.1)).comp (tendsto_add_atTop_nat 1)
  have hu : Tendsto (fun n : ℕ => 1/(1-2*(1-ε)^(n+1))) atTop (𝓝 1) := by
    have ht := (tendsto_const_nhds (x := (1:ℝ))).div
      ((tendsto_const_nhds (x := (1:ℝ))).sub (hp.const_mul 2)) (by norm_num)
    simpa only [Pi.div_def,Function.comp_def,mul_zero,sub_zero,div_one] using ht
  constructor
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (he.mono fun _ h => h.1.le.trans h.2.1)
      (he.mono fun _ h => h.2.2.1.trans h.2.2.2)
  · exact tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds hu
      (he.mono fun _ h => (h.1.le.trans h.2.1).trans h.2.2.1)
      (he.mono fun _ h => h.2.2.2)

end ParticleReview
