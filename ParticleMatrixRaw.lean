module

public import ParticleMatrixRawBand
public import ParticleMatrixAttempts

/-! # Growth of the limiting Gaussian variance for survivor tuning

First choose a multiplier κ. The late covariance interval scales
linearly with κ and is unchanged when only the attempt count changes.
The limits concern the Gaussian variance in G2T.40. -/

@[expose] public section
noncomputable section
open Filter Set NestedSampling
open scoped Topology MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {κ c C : ℝ}

theorem MatrixScaleBand.smul {B : ℝ → Matrix (Fin d) (Fin d) ℝ}
    (h : MatrixScaleBand B c C) (hκ : 0 < κ) :
    MatrixScaleBand (fun u => κ • B u) (κ*c) (κ*C) := by
  filter_upwards [h] with s hs
  have hl := smul_le_smul_of_nonneg_left hs.1 hκ.le
  have hu := smul_le_smul_of_nonneg_left hs.2 hκ.le
  rw [smul_smul,mul_left_comm] at hl hu
  exact ⟨hl,hu⟩

def rawScaleRatio (κ : ℝ) (n : ℕ) (b : ℝ) :=
  rawGaussianVariance (scaleAttempts M n) κ b / b

theorem rawScaleRatio_eq (κ : ℝ) (n : ℕ) :
    rawScaleRatio M κ n =ᶠ[atTop] matrixScaleRatio M (fun u => κ • oracleCov M u) n := by
  filter_upwards [eventually_ge_atTop (0:ℝ)] with b hb
  exact congrArg (· / b) (rawXiCov_strict_unit (scaleAttempts M n) κ hb)

private theorem rawCurve_measurable (κ : ℝ) :
    Measurable (fun u => κ • oracleCov M u) :=
  ((continuous_const (y := κ)).smul (continuous_oracleCov M)).measurable

/-- The sign is positive in both slots, including for different clock conventions. -/
theorem rawClock_cov (κ b : ℝ) (h h' : CutoffKind) :
    rawPhysicalCov M κ b (.logClock h) b (.logClock h') = rawGaussianVariance M κ b := by
  change (1 : ℝ) * 1 * rawGaussianVariance M κ b = _
  rw [one_mul,one_mul]

/-- For a given band and one-step bounds the mixing test suffices at
the current attempt count, without an additional asymptotic threshold. -/
theorem rawGaussian_growth {δ ε : ℝ} (hc : 0 < c)
    (hb : MatrixScaleBand (fun u => κ • oracleCov M u) c C)
    (hs : MatrixScaleBounds M c C δ ε) (hmix : (1-ε)^M.T < 1/2) :
    let R := fun b => rawGaussianVariance M κ b / b
    1 < 1/(1-2*δ^M.T) ∧ 1/(1-2*δ^M.T) ≤ liminf R atTop ∧
      liminf R atTop ≤ limsup R atTop ∧ limsup R atTop ≤ 1/(1-2*(1-ε)^M.T) := by
  intro R
  have he : R =ᶠ[atTop] fun b => matrixGaussianVariance M (fun u => κ • oracleCov M u) b / b := by
    filter_upwards [eventually_ge_atTop (0:ℝ)] with b h
    exact congrArg (· / b) (rawXiCov_strict_unit M κ h)
  rw [liminf_congr he,limsup_congr he]
  exact matrixGaussian_growth M hc (rawCurve_measurable M κ) hb hs hmix

/-- Fix κ before varying the number of attempts. In particular no
fixed-horizon activation probability is used in choosing δ and ε. -/
theorem rawGaussian_eventually (hκ : 0 < κ) :
    ∃ c C δ ε, 0 < c ∧ c ≤ C ∧ MatrixScaleBand (fun u => κ • oracleCov M u) c C ∧
      MatrixScaleBounds M c C δ ε ∧ ∀ᶠ n : ℕ in atTop,
      1 < 1/(1-2*δ^(n+1)) ∧
      1/(1-2*δ^(n+1)) ≤ liminf (rawScaleRatio M κ n) atTop ∧
      liminf (rawScaleRatio M κ n) atTop ≤ limsup (rawScaleRatio M κ n) atTop ∧
      limsup (rawScaleRatio M κ n) atTop ≤ 1/(1-2*(1-ε)^(n+1)) := by
  obtain ⟨c,C,hc,hcC,h⟩ := oracleCov_lateBand M
  have hb := MatrixScaleBand.smul (B := oracleCov M) (c := c) (C := C) h hκ
  have hl := mul_pos hκ hc
  have hu := mul_le_mul_of_nonneg_left hcC hκ.le
  obtain ⟨δ,ε,hs,he⟩ := matrixGaussian_eventually M hl hu (rawCurve_measurable M κ) hb
  refine ⟨_,_,δ,ε,hl,hu,hb,hs,?_⟩
  filter_upwards [he] with n hn
  rw [liminf_congr (rawScaleRatio_eq M κ n),limsup_congr (rawScaleRatio_eq M κ n)]
  exact hn

theorem rawGaussian_ideal (hκ : 0 < κ) :
    Tendsto (fun n => liminf (rawScaleRatio M κ n) atTop) atTop (𝓝 1) ∧
    Tendsto (fun n => limsup (rawScaleRatio M κ n) atTop) atTop (𝓝 1) := by
  obtain ⟨c,C,hc,hcC,h⟩ := oracleCov_lateBand M
  have hb := MatrixScaleBand.smul (B := oracleCov M) (c := c) (C := C) h hκ
  obtain ⟨hl,hu⟩ := matrixGaussian_ideal M (mul_pos hκ hc)
    (mul_le_mul_of_nonneg_left hcC hκ.le) (rawCurve_measurable M κ) hb
  exact ⟨hl.congr (fun n => liminf_congr (rawScaleRatio_eq M κ n).symm),
    hu.congr (fun n => limsup_congr (rawScaleRatio_eq M κ n).symm)⟩

/-- For each fixed T all sufficiently large multipliers give an
exponential lower bound, with the same exponent for those multipliers. -/
theorem rawGaussian_large :
    ∃ γ : ℝ, 0 < γ ∧ ∀ᶠ κ : ℝ in atTop, ∃ D : ℝ, 0 < D ∧
      ∀ᶠ b : ℝ in atTop, D * Real.exp (γ*b) ≤ rawGaussianVariance M κ b := by
  obtain ⟨c,C,hc,_,h⟩ := oracleCov_lateBand M
  obtain ⟨γ,hγ,he⟩ := matrixGaussian_large M
  refine ⟨γ,hγ,?_⟩
  have ht : Tendsto (fun κ : ℝ => κ*c) atTop atTop := tendsto_id.atTop_mul_const hc
  filter_upwards [ht.eventually he,eventually_gt_atTop 0] with κ hk hκ
  have hb := MatrixScaleBand.smul (B := oracleCov M) (c := c) (C := C) h hκ
  obtain ⟨D,hD,hd⟩ := hk _ (rawCurve_measurable M κ) (hb.mono fun _ hs => hs.1)
  refine ⟨D,hD,?_⟩
  filter_upwards [hd,eventually_ge_atTop 0] with b h hb
  rwa [rawXiCov_strict_unit M κ hb]

end ParticleReview
