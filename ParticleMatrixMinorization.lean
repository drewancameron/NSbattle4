module

public import ParticleScaleMinorization
public import ParticleAdaptiveScale
public import ParticleAdaptiveDensity

/-! # Uniform minorization for matrix Gaussian attempts

Compare with the narrower isotropic increment before the Metropolis
test. The common time factor cancels from the determinant ratio. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory NestedSampling Filter Set
open scoped MatrixOrder
namespace ParticleReview
variable {d : ℕ} (M : Model d)

private theorem narrow_gaussian_le {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C)
    {t : ℝ} (ht : 0 < t) {B : Matrix (Fin d) (Fin d) ℝ}
    (hl : (t*c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B)
    (hu : B ≤ (t*C) • (1 : Matrix (Fin d) (Fin d) ℝ)) :
    multivariateGaussian 0 ((t*c) • (1 : Matrix (Fin d) (Fin d) ℝ)) ≤
      ENNReal.ofReal (Real.sqrt (C^d / c^d)) • multivariateGaussian 0 B := by
  have hC := hc.trans_le hcC
  have hb := posDef_of_scalar_lower (mul_pos ht hc) hl
  apply gaussianMeasure_le_of_le (Matrix.PosDef.one.smul (mul_pos ht hc)) hb hl
  apply (gaussian_sqrt_det_mono hb (Matrix.PosDef.one.smul (mul_pos ht hC)) hu).trans
  simp only [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one,mul_pow]
  rw [← Real.sqrt_mul (by positivity), mul_assoc,mul_div_cancel₀ _ (by positivity : c^d ≠ 0)]

/-- A single constant works for all late levels, every covariance in
the band at that level and every live seed, before taking powers. -/
theorem matrixMinorizes {c C : ℝ} (hc : 0 < c) (hcC : c ≤ C) :
    ∃ ε ∈ Ioo (0:ℝ) 1, ∀ᶠ s : ℝ in atTop, ∀ B : Matrix (Fin d) (Fin d) ℝ,
      (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B →
      B ≤ (Real.exp (-2*s/d) * C) • (1 : Matrix (Fin d) (Fin d) ℝ) →
      ScaleMinorizes M s (randomWalkKernel M (multivariateGaussian 0 B)) ε := by
  obtain ⟨ε,hε,h⟩ := scaleMinorizes M (Real.sqrt_pos.mpr hc)
  let K := Real.sqrt (C^d / c^d)
  have hC := hc.trans_le hcC
  have hk : 0 < K := by unfold K; positivity
  refine ⟨min (ε / K) ε,⟨lt_min (div_pos hε.1 hk) hε.1,
    lt_of_le_of_lt (min_le_right _ _) hε.2⟩,?_⟩
  filter_upwards [h] with s hs
  intro B hl hu f hf hn x hx
  have hp : scaleNormal d (Real.sqrt c) s ≤ ENNReal.ofReal K • multivariateGaussian 0 B := by
    rw [← multivariateGaussian_scaleCovariance (Real.sqrt_nonneg c),scaleCovariance_eq,
      Real.sq_sqrt hc.le]
    exact narrow_gaussian_le hc hcC (Real.exp_pos _) hl hu
  obtain ⟨L,hL⟩ := hf.bound
  have hm := hs f hf hn x hx
  rw [scaleKernel,refreshStep_randomWalkKernel M _ _ f hf.meas hL] at hm
  rw [refreshStep_randomWalkKernel M _ _ f hf.meas hL]
  let g z := attemptPayoff M (r s) f (x,z)
  have hi : Integrable g (multivariateGaussian 0 B) :=
    .of_bound ((measurable_attemptPayoff M (r s) hf.meas).comp
      measurable_prodMk_left).aestronglyMeasurable L
        (ae_of_all _ fun z => abs_attemptPayoff_le M (r s) hL (x,z))
  have hg : 0 ≤ g := by
    intro z
    have ha := massAcceptance_mem_Icc M (r s) x (x+z)
    exact add_nonneg (mul_nonneg ha.1 (hn _)) (mul_nonneg (sub_nonneg.mpr ha.2) (hn _))
  have hv : 0 ≤ fluidLiveMean M s f := by
    apply div_nonneg _ (Real.exp_pos _).le
    apply integral_nonneg
    intro y
    unfold cutTest
    split
    · exact hn _
    · exact le_rfl
  apply (mul_le_mul_of_nonneg_right (min_le_left _ _) hv).trans
  rw [div_mul_eq_mul_div,div_le_iff₀ hk,mul_comm _ K]
  apply hm.trans
  simpa only [integral_smul_measure,ENNReal.toReal_ofReal hk.le,smul_eq_mul] using
    integral_mono_measure hp (ae_of_all _ hg) (hi.smul_measure ENNReal.ofReal_ne_top)

end ParticleReview
