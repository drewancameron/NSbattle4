module

public import ParticleAdaptive
public import ParticleAdaptiveDensity
public import ParticleAdaptiveEnvelope
public import ParticleAdaptiveConcentration

/-! # G3.7–10 on the fitted and oracle Gaussian rows

The two rules use one deterministic comparison on the fixed horizon.
Its constants depend on the matrix interval and T, independently of the
scaling multiplier inside the clip, the row and the survivor positions. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {c C H : ℝ}

/-- Covariance range through the last pre-birth index. -/
def InGaussianBand (S : AdaptiveRule M) (m C H : ℝ) : Prop :=
  ∀ {n k : ℕ}, k ≤ completed n H → ∀ X o,
    ∃ B ∈ Set.Icc (m • (1 : Matrix (Fin d) (Fin d) ℝ)) (C • (1 : Matrix (Fin d) (Fin d) ℝ)),
      S.select n k X o = gaussianSchedule M B

theorem clippedRule_band (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    InGaussianBand M (clippedRule M c C κ) (Real.exp (-2*H/d)*c) C H :=
  fun hk X o => ⟨_, (clippedMatrix_horizon M c C κ hc hcC hH hk X o).1, rfl⟩

theorem oracleRule_band (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    InGaussianBand M (oracleRule M c C κ) (Real.exp (-2*H/d)*c) C H :=
  fun hk X o => ⟨_, (clippedMatrix_horizon M c C κ hc hcC hH hk X o).2, rfl⟩

theorem bandLower_le (hc : 0 < c) (hcC : c ≤ C) (hH : 0 ≤ H) :
    Real.exp (-2*H/d)*c ≤ C :=
  (mul_le_of_le_one_left hc.le (Real.exp_le_one_iff.mpr
    (div_nonpos_of_nonpos_of_nonneg (by linarith) (Nat.cast_nonneg d)))).trans hcC

private theorem reference_invariant (C : ℝ) :
    (randomWalkKernel M (multivariateGaussian 0
      (C • (1 : Matrix (Fin d) (Fin d) ℝ)))).Invariant M.prior := by
  let := (gaussianSchedule M (C • (1 : Matrix (Fin d) (Fin d) ℝ))).markov ⟨0,M.T_pos⟩
  exact (gaussianSchedule_reversible M (C • (1 : Matrix (Fin d) (Fin d) ℝ)) ⟨0,M.T_pos⟩).invariant

/-- A single comparison operator for the whole row, independent of the
cloud and fresh order at each birth. -/
def gaussianEnvelope {m : ℝ} (hm : 0 < m) (hmC : m ≤ C)
    {S : AdaptiveRule M} (h : InGaussianBand M S m C H) : S.Envelope H where
  L := (1+Real.sqrt (C^d / m^d))^M.T
  one_le := one_le_pow₀ (le_add_of_nonneg_right (Real.sqrt_nonneg _))
  op f := walkEnvelope M (multivariateGaussian 0 (C • (1 : Matrix (Fin d) (Fin d) ℝ)))
    (Real.sqrt (C^d / m^d)) f M.T
  properties hf hn hb := by
    obtain ⟨ha,hb,hc,hd⟩ := walkEnvelope_properties M _ (reference_invariant M C)
      (Real.sqrt_nonneg (C^d / m^d)) hf hn hb M.T
    exact ⟨ha,hb,hc,hd.le⟩
  dominates := by
    intro n k hk X o q f B₀ hf hn hb
    obtain ⟨B,hB,he⟩ := h hk X o
    rw [he,gaussianSchedule_moves]
    exact refreshProduct_le_walkEnvelope M _ (reference_invariant M C) (Real.sqrt_nonneg _)
      (gaussianMeasure_le hm hmC hB) q hf hn hb _

def clippedEnvelope (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    (clippedRule M c C κ).Envelope H :=
  gaussianEnvelope M (mul_pos (Real.exp_pos _) hc) (bandLower_le hc hcC hH)
    (clippedRule_band M hc hcC κ hH)

def oracleEnvelope (hc : 0 < c) (hcC : c ≤ C) (κ : ℝ) (hH : 0 ≤ H) :
    (oracleRule M c C κ).Envelope H :=
  gaussianEnvelope M (mul_pos (Real.exp_pos _) hc) (bandLower_le hc hcC hH)
    (oracleRule_band M hc hcC κ hH)

end ParticleReview
