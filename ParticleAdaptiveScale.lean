module

public import ParticleAdaptiveGaussian
public import ParticleAdaptiveFit

/-! # Equal clipping bounds recover the deterministic Gaussian scale

The simulator uses the same whitening map and the same acceptance uniforms
in both constructions. Thus the selected schedules agree as realized
draws, including on tied rows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator
namespace ParticleReview
variable {d : ℕ} (M : Model d) {σ : ℝ}

def scaleCovariance (d : ℕ) (σ s : ℝ) : Matrix (Fin d) (Fin d) ℝ :=
  (σ * Real.exp (-s / (d:ℝ)))^2 • 1

theorem scaleCovariance_eq (d : ℕ) (σ s : ℝ) :
    scaleCovariance d σ s = (Real.exp (-2*s/d) * σ^2) • 1 := by
  rw [scaleCovariance,mul_pow,sq (Real.exp _),← Real.exp_add, mul_comm (σ^2)]
  rw [show -s / (d:ℝ) + -s / (d:ℝ) = -2*s/d by ring]

theorem sqrt_scaleCovariance (d : ℕ) (hσ : 0 ≤ σ) (s : ℝ) :
    CFC.sqrt (scaleCovariance d σ s) = (σ * Real.exp (-s / (d:ℝ))) • 1 := by
  apply CFC.sqrt_unique
  · rw [smul_mul_assoc,mul_smul_comm,one_mul,smul_smul,scaleCovariance,sq]
  · exact (Matrix.PosSemidef.one.smul (mul_nonneg hσ (Real.exp_pos _).le)).nonneg

theorem gaussianIncrement_scaleCovariance (hσ : 0 ≤ σ) (s : ℝ) :
    gaussianIncrement M (scaleCovariance d σ s) = scaleIncrement M σ s := by
  funext z
  rw [gaussianIncrement,sqrt_scaleCovariance d hσ,map_smul,map_one]
  rfl

theorem multivariateGaussian_scaleCovariance (hσ : 0 ≤ σ) (s : ℝ) :
    multivariateGaussian 0 (scaleCovariance d σ s) = scaleNormal d σ s := by
  unfold multivariateGaussian
  rw [sqrt_scaleCovariance d hσ,map_smul,map_one]
  simp [scaleNormal]

private theorem schedule_ext {S R : RefreshSchedule M} (hk : S.kernel = R.kernel)
    (hd : S.draw = R.draw) : S = R := by
  cases S
  cases R
  simp_all

theorem gaussianSchedule_scaleCovariance (hσ : 0 ≤ σ) (s : ℝ) :
    gaussianSchedule M (scaleCovariance d σ s) = scaleSchedule M σ s := by
  apply schedule_ext
  · funext i
    change randomWalkKernel M (multivariateGaussian 0 (scaleCovariance d σ s)) =
      randomWalkKernel M (scaleNormal d σ s)
    ext x : 1
    change ((multivariateGaussian 0 (scaleCovariance d σ s)).prod unitDraw).map
      (attempt M.toSamplerData 0 x) =
        ((scaleNormal d σ s).prod unitDraw).map (attempt M.toSamplerData 0 x)
    rw [multivariateGaussian_scaleCovariance hσ]
  · funext i x e
    change gaussianDraw M (scaleCovariance d σ s) x e = scaleDraw M σ s x e
    rw [gaussianDraw,gaussianIncrement_scaleCovariance M hσ]
    rfl

/-- Event k+1 uses the deterministic time after k replacements. -/
def deterministicScaleRule (σ : ℝ) : AdaptiveRule M :=
  gaussianRule M (fun n k _ => scaleCovariance d σ ((k:ℝ)/population n))
    (fun _ _ => measurable_const)

theorem deterministicScaleRule_select (hσ : 0 ≤ σ) (n k : ℕ)
    (X : Label n → Point d) (o : OrderCode n) :
    (deterministicScaleRule M σ).select n k X o = scaleSchedule M σ ((k:ℝ)/population n) :=
  gaussianSchedule_scaleCovariance M hσ _

theorem survivorFit_equal_clip (σ κ : ℝ) (n k : ℕ) (X : Fin (n+1) → Point d) :
    survivorFit (σ^2) (σ^2) κ n k X = scaleCovariance d σ ((k:ℝ)/population n) := by
  obtain ⟨hl,hu⟩ := survivorFit_bounds (le_refl (σ^2)) κ n k X
  rw [scaleCovariance_eq]
  exact le_antisymm hu hl

/-- Equal clipping bounds remove all dependence on the survivor cloud.
Equality of rules gives the same live arrays on the original noise space. -/
theorem gaussianRule_equal_clip (σ κ : ℝ) :
    gaussianRule M (survivorFit (σ^2) (σ^2) κ)
      (measurable_survivorFit (σ^2) (σ^2) κ) = deterministicScaleRule M σ := by
  unfold deterministicScaleRule
  congr 1
  funext n k X
  exact survivorFit_equal_clip σ κ n k X

theorem gaussianRule_equal_clip_select (hσ : 0 ≤ σ) (κ : ℝ) (n k : ℕ)
    (X : Label n → Point d) (o : OrderCode n) :
    (gaussianRule M (survivorFit (σ^2) (σ^2) κ)
      (measurable_survivorFit (σ^2) (σ^2) κ)).select n k X o =
      scaleSchedule M σ ((k:ℝ)/population n) := by
  rw [gaussianRule_equal_clip, deterministicScaleRule_select M hσ]

end ParticleReview
