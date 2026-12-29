module

public import ParticleAdaptiveClip
import all EvidenceProposalDensity

/-! # Target A. Gaussian proposal domination

For G2T.3 the increment law is on the physical space, before the MH
test and censoring. Multiplication by the square root of the determinant
makes that law monotone in the covariance. Its total mass then also
gives the required determinant comparison. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Matrix WithLp NestedSampling
open scoped MatrixOrder Matrix.Norms.L2Operator ENNReal RealInnerProductSpace
namespace ParticleReview

variable {d : ℕ} {A B : Matrix (Fin d) (Fin d) ℝ}

private theorem inverse_antitone (ha : A.PosDef) (hb : B.PosDef) (hab : A ≤ B) :
    B⁻¹ ≤ A⁻¹ := by
  have hp := (ha.posSemidef.mul_mul_conjTranspose_same (A⁻¹ - B⁻¹)).add
    ((Matrix.le_iff.mp hab).mul_mul_conjTranspose_same B⁻¹)
  rw [conjTranspose_sub,ha.inv.isHermitian.eq,hb.inv.isHermitian.eq,sub_mul,
    nonsing_inv_mul _ (A.isUnit_iff_isUnit_det.mp ha.isUnit),mul_sub (B⁻¹) B A,
    nonsing_inv_mul _ (B.isUnit_iff_isUnit_det.mp hb.isUnit),← mul_add,
    sub_add_cancel,sub_mul,one_mul,mul_assoc,
    mul_nonsing_inv _ (A.isUnit_iff_isUnit_det.mp ha.isUnit),mul_one] at hp
  exact hp

private theorem gaussian_energy (ha : A.PosDef) (v : Point d) :
    ‖Matrix.toEuclideanCLM (𝕜 := ℝ) ((CFC.sqrt A)⁻¹) v‖^2 =
      star v.ofLp ⬝ᵥ A⁻¹ *ᵥ v.ofLp := by
  let R := CFC.sqrt A
  have hr : R.PosSemidef := (CFC.sqrt_nonneg A).posSemidef
  have hu : IsUnit R.det := R.isUnit_iff_isUnit_det.mp
    ((CFC.isUnit_sqrt_iff _ ha.posSemidef.nonneg).mpr ha.isUnit)
  have hi : A⁻¹ = R⁻¹ * R⁻¹ := by
    apply Matrix.inv_eq_left_inv
    rw [← show R * R = A from CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg,
      mul_assoc, nonsing_inv_mul_cancel_left _ _ hu, nonsing_inv_mul _ hu]
  let W := Matrix.toEuclideanCLM (𝕜 := ℝ) R⁻¹
  have he : ContinuousLinearMap.adjoint W = W := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    unfold W
    rw [← map_star,Matrix.star_eq_conjTranspose,hr.inv.isHermitian.eq]
  change ‖W v‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_left,he]
  change ⟪(W * W) v, v⟫ = _
  unfold W
  rw [← map_mul,← hi, EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

private theorem gaussian_shape (v : Point d) :
    (∏ i, gaussianPDF 0 1 (v i)) =
      ENNReal.ofReal ((Real.sqrt (2*Real.pi))⁻¹ ^ d * Real.exp (-‖v‖^2/2)) := by
  change (∏ i, ENNReal.ofReal (gaussianPDFReal 0 1 (v i))) = _
  rw [← ENNReal.ofReal_prod_of_nonneg (fun _ _ => gaussianPDFReal_nonneg ..)]
  simp only [gaussianPDFReal,NNReal.coe_one,mul_one,sub_zero,Finset.prod_mul_distrib,
    Finset.prod_const,Finset.card_univ,Fintype.card_fin,← Real.exp_sum,← Finset.sum_div,
    Finset.sum_neg_distrib,EuclideanSpace.norm_sq_eq,Real.norm_eq_abs,sq_abs]

private theorem scaled_gaussian_density (ha : A.PosDef) :
    ENNReal.ofReal (Real.sqrt A.det) • multivariateGaussian 0 A =
      volume.withDensity (fun v : Point d => ENNReal.ofReal
        ((Real.sqrt (2*Real.pi))⁻¹ ^ d * Real.exp (-(star v.ofLp ⬝ᵥ A⁻¹ *ᵥ v.ofLp)/2))) := by
  let R := CFC.sqrt A
  let L := Matrix.toEuclideanCLM (𝕜 := ℝ) R
  let W := Matrix.toEuclideanCLM (𝕜 := ℝ) (R⁻¹)
  have hu : IsUnit R.det := R.isUnit_iff_isUnit_det.mp
    ((CFC.isUnit_sqrt_iff _ ha.posSemidef.nonneg).mpr ha.isUnit)
  have hwl : W * L = 1 := by
    unfold W L
    rw [← map_mul,nonsing_inv_mul R hu,map_one]
  have hd : L.toLinearMap.det = R.det := LinearMap.det_toLpLin 2 R
  have hs : Real.sqrt A.det = |R.det| := by
    have he : R.det ^ 2 = A.det := by
      rw [sq,← det_mul,show R * R = A from CFC.sqrt_mul_sqrt_self _ ha.posSemidef.nonneg]
    rw [← he,Real.sqrt_sq_eq_abs]
  let g := fun x : Point d => ∏ i, gaussianPDF 0 1 (W x i)
  have hm : Measurable g := by
    apply Finset.measurable_fun_prod
    intro i _
    exact (measurable_gaussianPDFReal 0 1).ennreal_ofReal.comp
      (((PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i).comp W.continuous).measurable)
  change _ • (stdGaussian (Point d)).map (fun x => 0 + L x) = _
  simp only [zero_add, SamplerData.normal_std]
  have hp := SamplerData.push_density (f := fun x : Point d => ∏ i, gaussianPDF 0 1 (x i))
    L.continuous.measurable (Measure.map_linearMap_addHaar_eq_smul_addHaar volume
      (hd.trans_ne hu.ne_zero))
    hm (fun z => by
      have hz : W (L z) = z := congrArg (fun T : Point d →L[ℝ] Point d => T z) hwl
      simp only [g, hz])
  rw [hp, withDensity_smul_measure,smul_smul,hs,hd,abs_inv,
    ← ENNReal.ofReal_mul (abs_nonneg _),mul_inv_cancel₀ (abs_ne_zero.mpr hu.ne_zero),
    ENNReal.ofReal_one,one_smul]
  congr 1
  funext v
  unfold g
  rw [gaussian_shape,gaussian_energy ha]

/-- The unnormalised Gaussian measures are ordered as their covariance
matrices, including when the upper and lower matrices do not commute. -/
theorem scaled_gaussian_mono (ha : A.PosDef) (hb : B.PosDef) (hab : A ≤ B) :
    ENNReal.ofReal (Real.sqrt A.det) • multivariateGaussian 0 A ≤
      ENNReal.ofReal (Real.sqrt B.det) • multivariateGaussian 0 B := by
  rw [scaled_gaussian_density ha,scaled_gaussian_density hb]
  apply withDensity_mono
  refine ae_of_all _ fun v => ENNReal.ofReal_le_ofReal (mul_le_mul_of_nonneg_left
    (Real.exp_le_exp.mpr (div_le_div_of_nonneg_right (neg_le_neg ?_) (by norm_num)))
    (by positivity))
  have hv := (Matrix.le_iff.mp (inverse_antitone ha hb hab)).dotProduct_mulVec_nonneg v.ofLp
  rwa [Matrix.sub_mulVec, dotProduct_sub,sub_nonneg] at hv

theorem gaussian_sqrt_det_mono (ha : A.PosDef) (hb : B.PosDef) (hab : A ≤ B) :
    Real.sqrt A.det ≤ Real.sqrt B.det := by
  have h := (scaled_gaussian_mono ha hb hab) Set.univ
  simpa only [Measure.smul_apply,smul_eq_mul,measure_univ,mul_one,
    ENNReal.ofReal_le_ofReal_iff (Real.sqrt_nonneg _)] using h

theorem gaussianMeasure_le_of_le (ha : A.PosDef) (hb : B.PosDef) (hab : A ≤ B)
    {K : ℝ} (hk : Real.sqrt B.det ≤ Real.sqrt A.det * K) :
    multivariateGaussian 0 A ≤ ENNReal.ofReal K • multivariateGaussian 0 B := by
  have hp := Real.sqrt_pos.mpr ha.det_pos
  apply Measure.le_iff.mpr
  intro s _
  have hs := (scaled_gaussian_mono ha hb hab) s
  simp only [Measure.smul_apply,smul_eq_mul] at hs ⊢
  apply (ENNReal.mul_le_mul_iff_right (ENNReal.ofReal_pos.mpr hp).ne' ENNReal.ofReal_ne_top).mp
  rw [← mul_assoc,← ENNReal.ofReal_mul hp.le]
  exact hs.trans (mul_le_mul_left (ENNReal.ofReal_le_ofReal hk) _)

/-- Sharp determinant ratio envelope for an entire spectral interval.
The same Gaussian on the right is used for every covariance in the interval. -/
theorem gaussianMeasure_le {m C : ℝ} (hm : 0 < m) (hmC : m ≤ C)
    {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : B ∈ Set.Icc (m • (1 : Matrix (Fin d) (Fin d) ℝ)) (C • (1 : Matrix (Fin d) (Fin d) ℝ))) :
    multivariateGaussian 0 B ≤ ENNReal.ofReal (Real.sqrt (C^d / m^d)) •
      multivariateGaussian 0 (C • (1 : Matrix (Fin d) (Fin d) ℝ)) := by
  have hC := hm.trans_le hmC
  have hb := posDef_of_scalar_lower hm hB.1
  apply gaussianMeasure_le_of_le hb (Matrix.PosDef.one.smul hC) hB.2
  have hl := gaussian_sqrt_det_mono (Matrix.PosDef.one.smul hm) hb hB.1
  simp only [Matrix.det_smul,Matrix.det_one,Fintype.card_fin,mul_one] at hl ⊢
  rw [Real.sqrt_div (by positivity),mul_div_assoc',le_div_iff₀ (by positivity),mul_comm]
  gcongr

end ParticleReview
