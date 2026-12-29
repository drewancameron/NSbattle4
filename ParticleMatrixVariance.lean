module

public import ParticleAdaptiveRawCovariance
public import ParticleScaleAttempts

/-! # The Gaussian variance of a raw survivor fit

G2T.31–33 and G2T.39–40 on the strict unit test. The ordered
representation applies separately at initialization and at each
innovation time. Neither a common exceptional set of shell times nor
a positive lower bound on the terminal level is required. -/

@[expose] public section
noncomputable section
open MeasureTheory Set Filter NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) (κ : ℝ) {s b : ℝ}

def matrixGaussianVariance (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (b : ℝ) :=
  scaleClockVariance (fun u => gaussianSchedule M (B u)) b

def rawGaussianVariance (b : ℝ) :=
  let f := cutTest M (r b) (fun _ => 1)
  rawXiCov M κ b f b f

theorem rawBackward_strict_unit (hs : 0 ≤ s) (hsb : s ≤ b) :
    rawBackward M κ s b (cutTest M (r b) (fun _ => 1)) =
      scaleResponse (fun u => gaussianSchedule M (κ • oracleCov M u)) s b := by
  funext x
  exact (scaleResponse_ordered _ hs hsb x).symm

/-- For κ > 0 the strict unit record and both physical clocks use this
variance in their limiting Gaussian law, including at b = 0. -/
theorem rawXiCov_strict_unit (hb : 0 ≤ b) :
    rawGaussianVariance M κ b =
      matrixGaussianVariance M (fun u => κ • oracleCov M u) b := by
  have hm : Measurable (fun u => κ • oracleCov M u) :=
    ((continuous_const (y := κ)).smul (continuous_oracleCov M)).measurable
  rw [matrixGaussianVariance,scaleClock_covariance _ (gaussianSchedule_measurable M hm)
    (fun _ => gaussianSchedule_reversible M _) hb]
  dsimp only [rawGaussianVariance,rawXiCov]
  rw [min_self,rawBackward_strict_unit M κ le_rfl hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [rawBackward_strict_unit M κ hs.1.le hs.2.le]

/-- Only the eventual spectral band is imposed. The earlier part of
the curve enters the comparison on a fixed finite interval. -/
def MatrixScaleBand (B : ℝ → Matrix (Fin d) (Fin d) ℝ) (c C : ℝ) : Prop :=
  ∀ᶠ s : ℝ in atTop,
    (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B s ∧
    B s ≤ (Real.exp (-2*s/d) * C) • (1 : Matrix (Fin d) (Fin d) ℝ)

end ParticleReview
