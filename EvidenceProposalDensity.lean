module

public import SpatialEnvelope
import Mathlib.MeasureTheory.Measure.Lebesgue.EqHaar

/-! # Density of the actual Gaussian proposal on physical space

Whiten by the inverse of the positive square root used in
`multivariateGaussian`. The Jacobian matches the peak in SpatialEnvelope.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal
namespace NestedSampling.SamplerData
variable {d : ℕ}

def proposalDensity (D : SamplerData d) (e : Point d) : ℝ :=
  |((Matrix.toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt D.S)).toLinearMap.det)⁻¹| *
    ∏ i : Fin d, gaussianPDFReal 0 1 ((Matrix.toEuclideanCLM
      (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹) e) i)

theorem proposalDensity_nonneg (D : SamplerData d) (e : Point d) :
    0 ≤ D.proposalDensity e :=
  mul_nonneg (abs_nonneg _) (Finset.prod_nonneg fun _ _ => gaussianPDFReal_nonneg ..)

theorem measurable_proposalDensity (D : SamplerData d) : Measurable D.proposalDensity :=
  measurable_const.mul (Finset.measurable_fun_prod _ fun i _ =>
    (measurable_gaussianPDFReal 0 1).comp (((PiLp.continuous_apply 2 _ i).comp
      (Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹)).continuous).measurable))

theorem proposalDensity_le (D : SamplerData d) (e : Point d) :
    D.proposalDensity e ≤ (D.proposalDensityBound : ℝ) := by
  have hp (x : ℝ) : gaussianPDFReal 0 1 x ≤ gaussianPDFReal 0 1 0 := by
    simp only [gaussianPDFReal, sub_zero, zero_pow (by decide : 2 ≠ 0), neg_zero,
      zero_div, Real.exp_zero, mul_one]
    apply mul_le_of_le_one_right (by positivity)
    exact Real.exp_le_one_iff.mpr (div_nonpos_of_nonpos_of_nonneg
      (neg_nonpos.mpr (sq_nonneg _)) (by positivity))
  rw [proposalDensity, proposalDensityBound, NNReal.coe_mul, NNReal.coe_pow,
    Real.coe_toNNReal _ (gaussianPDFReal_nonneg ..), Real.coe_toNNReal _ (abs_nonneg _),
    mul_comm]
  apply mul_le_mul_of_nonneg_right _ (abs_nonneg _)
  simpa using (Finset.prod_le_prod₀ (s := Finset.univ) (fun _ _ => gaussianPDFReal_nonneg ..) (fun i _ => hp
    ((Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt D.S)⁻¹) e) i)))

private theorem push_density {A B : Type*} [MeasurableSpace A] [MeasurableSpace B]
    {μ : Measure A} {ν : Measure B} {T : A → B} (ht : Measurable T)
    (he : μ.map T = ν) {f : A → ℝ≥0∞} {g : B → ℝ≥0∞}
    (hg : Measurable g) (h : ∀ z, f z = g (T z)) :
    (μ.withDensity f).map T = ν.withDensity g := by
  subst ν
  ext S hs
  rw [Measure.map_apply ht hs, withDensity_apply _ (ht hs), withDensity_apply _ hs,
    setLIntegral_map hs hg ht]
  exact lintegral_congr h

private theorem normal_pi (d : ℕ) :
    Measure.pi (fun _ : Fin d => gaussianReal 0 1) =
      volume.withDensity (fun x : Fin d → ℝ => ∏ i, gaussianPDF 0 1 (x i)) := by
  induction d with
  | zero => simp [Measure.pi_of_empty _ 0, Measure.volume_pi_eq_dirac 0]
  | succ n ih =>
    let e := MeasurableEquiv.piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0
    have hg := (measurePreserving_piFinSuccAbove (fun _ : Fin (n+1) => gaussianReal 0 1) 0).symm
    have hv := (volume_preserving_piFinSuccAbove (fun _ : Fin (n+1) => ℝ) 0).symm
    have hp : Measurable (gaussianPDF 0 1) := (measurable_gaussianPDFReal 0 1).ennreal_ofReal
    have hm (k : ℕ) : Measurable (fun x : Fin k → ℝ => ∏ i, gaussianPDF 0 1 (x i)) :=
      Finset.measurable_fun_prod _ fun i _ => hp.comp (measurable_pi_apply i)
    rw [← hg.map_eq]
    change Measure.map e.symm ((gaussianReal 0 1).prod
      (Measure.pi fun _ : Fin n => gaussianReal 0 1)) = _
    rw [ih, gaussianReal_of_var_ne_zero _ one_ne_zero,
      prod_withDensity hp (hm n), ← Measure.volume_eq_prod]
    refine push_density hv.measurable hv.map_eq (hm (n+1)) ?_
    intro z
    rw [Fin.prod_univ_succ]
    simp [MeasurableEquiv.piFinSuccAbove_symm_apply, Fin.insertNthEquiv]

private theorem normal_std (d : ℕ) :
    stdGaussian (Point d) = volume.withDensity
      (fun x : Point d => ∏ i, gaussianPDF 0 1 (x i)) := by
  have h := PiLp.volume_preserving_toLp (Fin d)
  rw [← map_pi_eq_stdGaussian, normal_pi]
  have hm : Measurable (fun x : Point d => ∏ i, gaussianPDF 0 1 (x i)) := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp
      (PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).measurable
  exact push_density h.measurable h.map_eq hm (fun _ => rfl)

/-- The explicit density represents the centred multivariate Gaussian of
the sampler for every positive definite covariance matrix. -/
theorem proposal_eq_withDensity (D : SamplerData d) :
    D.proposal = volume.withDensity (fun e => ENNReal.ofReal (D.proposalDensity e)) := by
  let A := CFC.sqrt D.S
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) A
  let W := Matrix.toEuclideanCLM (𝕜 := ℝ) (A⁻¹)
  have ha : IsUnit A := (CFC.isUnit_sqrt_iff _ D.S_pos.posSemidef.nonneg).mpr D.S_pos.isUnit
  have hwl : W * L = 1 := by
    unfold W L
    rw [← map_mul, Matrix.nonsing_inv_mul A (A.isUnit_iff_isUnit_det.mp ha), map_one]
  have hu : IsUnit L := by
    change IsUnit ((Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)).toRingEquiv A)
    rw [isUnit_map_iff]
    exact ha
  have hd : L.toLinearMap.det ≠ 0 := by
    obtain ⟨u,hu⟩ := hu
    rw [← hu]
    exact (ContinuousLinearEquiv.unitsEquiv ℝ _ u).toLinearEquiv.isUnit_det'.ne_zero
  let g := fun x : Point d => ∏ i, gaussianPDF 0 1 (W x i)
  have hm : Measurable g := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp W.continuous).measurable)
  change (stdGaussian (Point d)).map (fun x => 0 + L x) = _
  simp only [zero_add, normal_std]
  have he := push_density (f := fun x : Point d => ∏ i, gaussianPDF 0 1 (x i))
    L.continuous.measurable (Measure.map_linearMap_addHaar_eq_smul_addHaar volume hd)
    hm (fun z => by
      have hz : W (L z) = z := congrArg (fun T : Point d →L[ℝ] Point d => T z) hwl
      simp only [g, hz])
  rw [he, withDensity_smul_measure, ← withDensity_smul _ hm]
  congr 1
  funext e
  rw [Pi.smul_apply, smul_eq_mul, proposalDensity, ENNReal.ofReal_mul (abs_nonneg _),
    ENNReal.ofReal_prod_of_nonneg (fun _ _ => gaussianPDFReal_nonneg ..)]
  rfl

end NestedSampling.SamplerData
