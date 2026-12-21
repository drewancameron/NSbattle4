module

public import ParticleAdaptiveClip
public import PriorMass
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Target A. The deterministic clipped covariance curve

The oracle uses prior moments restricted to the true mass cut. The
second moment in the model controls all coordinate products, including
at time zero. For negative times we use the formula for fluidLiveMean
as an extension, with no conditional probability interpretation. -/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d)

/-- The prior has a finite second moment in the physical norm. -/
theorem oraclePrior_secondMoment : Integrable (fun x => ‖x‖ ^ 2) M.prior := by
  change Integrable (fun x : Point d => ‖x‖ ^ 2)
    (volume.withDensity (fun x => ENNReal.ofReal (M.p x)))
  rw [integrable_withDensity_iff_integrable_smul' M.p_smooth.continuous.measurable.ennreal_ofReal
    (ae_of_all _ fun _ => ENNReal.ofReal_lt_top)]
  simpa only [ENNReal.toReal_ofReal (M.p_pos _).le,smul_eq_mul,mul_comm] using M.moment

/-- Continuity for any prior-integrable test, with the strict cut moving
in time. Only the level at the limiting time has to be null. -/
theorem continuous_fluidLiveMean_integrable {f : Point d → ℝ}
    (hf : Measurable f) (hi : Integrable f M.prior) :
    Continuous (fun s => fluidLiveMean M s f) := by
  have hr : Continuous r := Real.continuous_exp.comp continuous_id.neg
  rw [continuous_iff_continuousAt]
  intro t
  apply ContinuousAt.div _ hr.continuousAt (Real.exp_pos _).ne'
  apply continuousAt_of_dominated (bound := fun x => ‖f x‖)
  · exact Eventually.of_forall fun s => (Measurable.ite
      (measurableSet_lt M.measurable_mass measurable_const) hf measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun s => ae_of_all _ fun x => by
      unfold cutTest
      split <;> simp
  · exact hi.norm
  · have hnull : ∀ᵐ x ∂M.prior, M.mass x ≠ r t := by
      rw [ae_iff]
      simp only [not_not]
      change M.prior (M.mass ⁻¹' {r t}) = 0
      rw [← Measure.map_apply M.measurable_mass (measurableSet_singleton _),M.map_mass]
      exact measure_singleton _
    filter_upwards [hnull] with x hx
    rcases lt_or_gt_of_ne hx with h|h
    · apply (continuousAt_const (y := f x)).congr_of_eventuallyEq
      filter_upwards [hr.continuousAt.eventually_const_lt h] with s hs
      simp [cutTest,hs]
    · apply (continuousAt_const (y := (0:ℝ))).congr_of_eventuallyEq
      filter_upwards [hr.continuousAt.eventually_lt_const h] with s hs
      simp [cutTest,hs.not_gt]

private theorem coord_meas (i : Fin d) : Measurable (fun x : Point d => x i) :=
  (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable

theorem oraclePrior_coord (i : Fin d) : Integrable (fun x : Point d => x i) M.prior := by
  apply ((oraclePrior_secondMoment M).add (integrable_const (1:ℝ))).mono'
    (coord_meas i).aestronglyMeasurable
  exact ae_of_all _ fun x => (PiLp.norm_apply_le x i).trans
    (show ‖x‖ ≤ ‖x‖^2 + 1 by nlinarith [sq_nonneg (‖x‖-1)])

theorem oraclePrior_product (i j : Fin d) :
    Integrable (fun x : Point d => x i * x j) M.prior := by
  apply (oraclePrior_secondMoment M).mono' ((coord_meas i).mul (coord_meas j)).aestronglyMeasurable
  exact ae_of_all _ fun x => by
    rw [Pi.mul_apply,norm_mul,sq]
    exact mul_le_mul (PiLp.norm_apply_le x i) (PiLp.norm_apply_le x j)
      (norm_nonneg _) (norm_nonneg _)

/-- Covariance of the constrained prior for every nonnegative log mass. -/
def oracleCov (s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Matrix.of fun i j => fluidLiveMean M s (fun x => x i * x j) -
    fluidLiveMean M s (fun x => x i) * fluidLiveMean M s (fun x => x j)

theorem oracleCov_isHermitian (s : ℝ) : (oracleCov M s).IsHermitian := by
  ext i j
  simp only [Matrix.conjTranspose_apply,star_trivial,oracleCov,Matrix.of_apply,mul_comm]

theorem continuous_oracleCov : Continuous (oracleCov M) := by
  have hc (i : Fin d) := continuous_fluidLiveMean_integrable M
    (coord_meas i) (oraclePrior_coord M i)
  apply continuous_matrix
  intro i j
  exact (continuous_fluidLiveMean_integrable M ((coord_meas i).mul (coord_meas j))
    (oraclePrior_product M i j)).sub ((hc i).mul (hc j))

/-- The deterministic counterpart of the survivor fit. Clip the scaled
covariance and restore the squared physical length scale. -/
def oracleFit (c C κ s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  Real.exp (-2*s/d) • spectralClip c C ((κ * Real.exp (2*s/d)) • oracleCov M s)

theorem continuous_oracleFit (c C κ : ℝ) : Continuous (oracleFit M c C κ) := by
  let B (s : ℝ) := (κ * Real.exp (2*s/d)) • oracleCov M s
  have hB : Continuous B :=
    (show Continuous (fun s : ℝ => κ * Real.exp (2*s/d)) by fun_prop).smul
      (continuous_oracleCov M)
  have hs (s) : (B s).IsHermitian :=
    (oracleCov_isHermitian M s).smul (by simp [IsSelfAdjoint])
  exact (show Continuous (fun s : ℝ => Real.exp (-2*s/d)) by fun_prop).smul
    (continuous_spectralClip_comp c C hB hs)

theorem oracleFit_bounds {c C : ℝ} (hcC : c ≤ C) (κ s : ℝ) :
    (Real.exp (-2*s/d)*c) • 1 ≤ oracleFit M c C κ s ∧
    oracleFit M c C κ s ≤ (Real.exp (-2*s/d)*C) • 1 := by
  have hs : ((κ * Real.exp (2*s/d)) • oracleCov M s).IsHermitian :=
    (oracleCov_isHermitian M s).smul (by simp [IsSelfAdjoint])
  obtain ⟨h₁,h₂⟩ := spectralClip_bounds hcC hs
  have hp := (Real.exp_pos (-2*s/d)).le
  rw [mul_smul,mul_smul]
  exact ⟨smul_le_smul_of_nonneg_left h₁ hp,smul_le_smul_of_nonneg_left h₂ hp⟩

theorem oracleFit_posDef {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) (κ s : ℝ) :
    (oracleFit M c C κ s).PosDef :=
  posDef_of_scalar_lower (mul_pos (Real.exp_pos _) hc) (oracleFit_bounds M hcC κ s).1

end ParticleReview
