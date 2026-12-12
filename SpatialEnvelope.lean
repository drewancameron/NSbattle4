module

public import KernelComparison
public import ProposalDensity
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # A spatial bound for fixed-length Gaussian Metropolis replacements -/

@[expose] public section

noncomputable section
open MeasureTheory ProbabilityTheory Set Matrix WithLp
open scoped ENNReal NNReal MatrixOrder Matrix.Norms.L2Operator

namespace NestedSampling
variable {d : ℕ}

private theorem gaussianReal_le_peak_smul :
    gaussianReal 0 1 ≤ (gaussianPDFReal 0 1 0).toNNReal • (volume : Measure ℝ) := by
  rw [gaussianReal_of_var_ne_zero _ one_ne_zero]
  have h : gaussianPDF 0 1 ≤ᵐ[volume] fun _ => (gaussianPDF 0 1 0) := ae_of_all _ fun x => by
    apply ENNReal.ofReal_le_ofReal
    simp only [gaussianPDFReal, sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero, zero_div,
      Real.exp_zero, mul_one]
    apply mul_le_of_le_one_right (by positivity)
    apply Real.exp_le_one_iff.mpr
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  simpa [gaussianPDF, withDensity_const, ENNReal.ofReal, Measure.coe_nnreal_smul] using withDensity_mono h

private theorem pi_gaussian_le_peak_smul (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) ≤
      (gaussianPDFReal 0 1 0).toNNReal ^ d • (volume : Measure (Fin d → ℝ)) := by
  let c := (gaussianPDFReal 0 1 0).toNNReal
  induction d with
  | zero => simp [Measure.pi_of_empty _ 0, Measure.volume_pi_eq_dirac 0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have h := Measure.map_mono (Measure.prod_mono gaussianReal_le_peak_smul ih) e.symm.measurable
    rw [Measure.prod_smul_left, Measure.prod_smul_right, smul_smul, Measure.map_smul _ e.symm.measurable.aemeasurable, hg.map_eq, ← Measure.volume_eq_prod, hv.map_eq] at h
    simpa only [pow_succ', c] using h

/-- The centred proposal-density peak: the product standard-normal peak divided by the
absolute volume determinant of the positive covariance square root. -/
def SamplerData.proposalDensityBound (D : SamplerData d) : ℝ≥0 :=
  (gaussianPDFReal 0 1 0).toNNReal ^ d *
    (|((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.S)).toLinearMap.det)⁻¹|).toNNReal

theorem SamplerData.proposal_le_densityBound (D : SamplerData d) :
    D.proposal ≤ D.proposalDensityBound • volume := by
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.S)
  let c := (gaussianPDFReal 0 1 0).toNNReal ^ d
  have hs : stdGaussian (Point d) ≤ c • volume := by
    have hv := PiLp.volume_preserving_toLp (Fin d)
    have h := Measure.map_mono (pi_gaussian_le_peak_smul d) hv.measurable
    rwa [map_pi_eq_stdGaussian, Measure.map_smul _ hv.measurable.aemeasurable, hv.map_eq] at h
  have hu : IsUnit L := by
    change IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toRingEquiv (CFC.sqrt D.S))
    rw [isUnit_map_iff]
    exact (CFC.isUnit_sqrt_iff _ D.S_pos.posSemidef.nonneg).mpr D.S_pos.isUnit
  have hd : L.toLinearMap.det ≠ 0 := by
    obtain ⟨u, hu⟩ := hu
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ _ u).toLinearEquiv.isUnit_det'.ne_zero
  change (stdGaussian (Point d)).map (fun x => 0 + L x) ≤ _
  simp only [zero_add]
  have h := Measure.map_mono hs L.continuous.measurable
  rw [Measure.map_smul _ L.continuous.measurable.aemeasurable] at h
  change (stdGaussian (Point d)).map _ ≤ c • Measure.map L.toLinearMap volume at h
  rw [Measure.map_linearMap_addHaar_eq_smul_addHaar _ hd] at h
  simpa [SamplerData.proposalDensityBound, c, L, ENNReal.ofReal, Measure.coe_nnreal_smul, smul_smul] using h

/-- Cutoff-independent spatial envelope constant for exactly T attempts. -/
def replacementSpatialConstant (M : Model d) : ℝ := M.T * (M.toSamplerData.proposalDensityBound : ℝ)

theorem replacementSpatialConstant_nonneg (M : Model d) : 0 ≤ replacementSpatialConstant M :=
  mul_nonneg (Nat.cast_nonneg _) (NNReal.coe_nonneg _)

/-- The same density bound holds for the candidate translated from any physical seed. -/
theorem SamplerData.integral_translated_proposal_le (D : SamplerData d) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) (hi : Integrable f volume) (x : Point d) :
    ∫ e, f (x + e) ∂D.proposal ≤ (D.proposalDensityBound : ℝ) * ∫ y, f y := by
  have hμ := Measure.map_mono D.proposal_le_densityBound (measurable_const_add x)
  rw [Measure.map_smul _ (measurable_const_add x).aemeasurable, map_add_left_eq_self (volume : Measure (Point d)) x] at hμ
  rw [← integral_map (measurable_const_add x).aemeasurable hf.aestronglyMeasurable]
  exact (integral_mono_measure hμ (ae_of_all _ hpos) hi.smul_measure_nnreal).trans_eq
    (integral_smul_nnreal_measure _ _)

/-- Each attempt adds at most one translated proposal contribution. Rejections preserve
the current test and convex averaging preserves the spatially constant remainder. -/
theorem iterate_attemptTest_le_spatialEnvelope (M : Model d) (a : ℝ) (k : ℕ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hi : Integrable f volume)
    (x : Point d) :
    ((attemptTest M a)^[k] f) x ≤ f x + k * (M.toSamplerData.proposalDensityBound : ℝ) * ∫ y, f y := by
  let C := (M.toSamplerData.proposalDensityBound : ℝ) * ∫ y, f y
  suffices bound : ∀ j : ℕ, ∀ y, ((attemptTest M a)^[j] f) y ≤ f y + j * C by
    simpa only [C, mul_assoc] using bound k x
  intro j
  induction j with
  | zero => simp
  | succ j ih =>
    intro y
    let g := (attemptTest M a)^[j] f
    have hg : Measurable g := measurable_iterate_attemptTest M a j hf
    have hgb := abs_iterate_attemptTest_le M a j hb
    have hpay : Integrable (fun e => attemptPayoff M a g (y,e)) M.proposal :=
      .of_bound ((measurable_attemptPayoff M a hg).comp
        (f := fun e : Point d => (y,e)) (measurable_const.prodMk measurable_id)).aestronglyMeasurable B
        (ae_of_all _ fun e => abs_attemptPayoff_le M a hgb (y,e))
    have hfy : Integrable (fun e => f (y+e)) M.proposal :=
      .of_bound (hf.comp (measurable_const_add y)).aestronglyMeasurable B (ae_of_all _ fun e => hb _)
    rw [Function.iterate_succ_apply', attemptTest_eq_integral]
    calc
      _ ≤ ∫ e, (f y + j * C) + f (y + e) ∂M.proposal := by
        apply integral_mono hpay ((integrable_const _).add hfy)
        intro e
        let α := massAcceptance M a y (y+e)
        have hα : α ∈ Icc 0 1 := massAcceptance_mem_Icc M a y (y+e)
        change α * g (y+e) + (1-α) * g y ≤ _
        calc
          _ ≤ α * (f (y+e) + j*C) + (1-α) * (f y + j*C) :=
            add_le_add (mul_le_mul_of_nonneg_left (ih _) hα.1)
              (mul_le_mul_of_nonneg_left (ih _) (sub_nonneg.mpr hα.2))
          _ ≤ _ := by
            change _ ≤ (f y + j*C) + f (y+e)
            nlinarith [mul_nonneg hα.1 (hpos y), mul_nonneg (sub_nonneg.mpr hα.2) (hpos (y+e))]
      _ = f y + j*C + ∫ e, f (y+e) ∂M.proposal := by rw [integral_add (integrable_const _) hfy]; simp
      _ ≤ f y + j*C + C := add_le_add_right (M.toSamplerData.integral_translated_proposal_le hf hpos hi y) _
      _ = f y + (↑(j+1) : ℝ)*C := by push_cast; ring

/-- G2T.8 and the kernel input to S1 Lemma 4, for all bounded nonnegative integrable
Borel tests, every cutoff, and every physical seed. -/
theorem replacementTest_le_spatialEnvelope (M : Model d) (a : ℝ) {f : Point d → ℝ}
    (hf : Measurable f) (hpos : 0 ≤ f) {B : ℝ} (hb : ∀ x, |f x| ≤ B) (hi : Integrable f volume)
    (x : Point d) :
    replacementTest M a f x ≤ f x + replacementSpatialConstant M * ∫ y, f y :=
  iterate_attemptTest_le_spatialEnvelope M a M.T hf hpos hb hi x

end NestedSampling
