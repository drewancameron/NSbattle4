module

public import ParticleAdaptiveBackward
public import ParticleScale
import all ParticleAdaptiveBackward

/-! # Consistency of the record covariance with the scaling calculation

For a fixed terminal time b the strict cut at r b is a bounded Borel
record test. Its ordered response loses the physical shell term at each
earlier integration time. This identification concerns the covariance
of that record and makes no assertion about a random cutoff. -/

@[expose] public section
noncomputable section
open NestedSampling MeasureTheory Set
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) (c C κ : ℝ) {s b : ℝ}

theorem oracleBackward_strict_unit (hs : 0 ≤ s) (hsb : s ≤ b) :
    oracleBackward M c C κ s b (cutTest M (r b) (fun _ => 1)) =
      scaleResponse (fun u => gaussianSchedule M (oracleFit M c C κ u)) s b := by
  funext x
  rw [scaleResponse_ordered _ hs hsb]
  exact tsum_congr fun k => oracleBackwardTerm_eq_integral M c C κ k s b _ x

/-- The covariance includes both initialization and innovations. -/
theorem oracleXiCov_strict_unit (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    oracleXiCov M c C κ b f b f =
      scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b := by
  intro f
  rw [scaleClock_covariance _ (gaussianSchedule_measurable M
    (continuous_oracleFit M c C κ).measurable) (fun _ => gaussianSchedule_reversible M _) hb]
  dsimp only [oracleXiCov, f]
  rw [min_self, oracleBackward_strict_unit M c C κ le_rfl hb]
  congr 1
  apply setIntegral_congr_fun measurableSet_Ioo
  intro s hs
  dsimp only
  rw [oracleBackward_strict_unit M c C κ hs.1.le hs.2.le]

/-- Identical clip endpoints recover the variance used in the fixed-attempt
growth theorem, for each individual b before any large-b limit. -/
theorem oracleXiCov_equal_clip_strict_unit {σ : ℝ} (hσ : 0 ≤ σ) (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    oracleXiCov M (σ^2) (σ^2) κ b f b f = scaledGaussianVariance M σ b := by
  intro f
  have he : (fun u => gaussianSchedule M (oracleFit M (σ^2) (σ^2) κ u)) =
      scaleSchedule M σ := by
    funext u
    rw [← gaussianSchedule_scaleCovariance M hσ,scaleCovariance_eq]
    obtain ⟨hl,hu⟩ := oracleFit_bounds M (le_refl (σ^2)) κ u
    rw [le_antisymm hu hl]
  exact (oracleXiCov_strict_unit M (σ^2) (σ^2) κ hb).trans
    (congrArg (fun S => scaleClockVariance S b) he)

end ParticleReview
