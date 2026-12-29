module

public import Challenge
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Short intervals under projections of the original Gaussian

The covariance is fixed and positive definite. Compactness of the unit
sphere gives one positive lower bound for all projected variances.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Metric Real NestedSampling
open scoped RealInnerProductSpace NNReal
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

private theorem energy_projection_floor :
    ∃ c : ℝ, 0 < c ∧ ∀ u : Point d, ‖u‖ = 1 →
      c ≤ variance (innerSL ℝ u) M.proposal := by
  let Q := multivariateGaussian (0 : Point d) M.S
  let V := fun u => covarianceBilin Q u u
  have hV : Continuous V := by unfold V; fun_prop
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr M.dim
  obtain ⟨y,hy⟩ := exists_norm_eq (Point d) (show (0:ℝ) ≤ 1 from zero_le_one)
  obtain ⟨x,hx,hmin⟩ := (isCompact_sphere (0 : Point d) 1).exists_isMinOn
    ⟨y,mem_sphere_zero_iff_norm.mpr hy⟩ hV.continuousOn
  refine ⟨V x,?_,fun u hu => (hmin (mem_sphere_zero_iff_norm.mpr hu)).trans_eq
    (covarianceBilin_self (μ := Q) IsGaussian.memLp_two_id u)⟩
  have hx' : (fun i => x i) ≠ 0 := by
    intro h
    have h0 : x = 0 := by ext i; exact congrFun h i
    simp [h0] at hx
  unfold V Q
  rw [covarianceBilin_multivariateGaussian M.S_pos.posSemidef]
  simpa only [Pi.star_apply,star_trivial] using M.S_pos.dotProduct_mulVec_pos hx'

private theorem energy_interval {c : ℝ} (hc : 0 < c) {v : ℝ≥0} (hv : c ≤ v)
    {l r : ℝ} (hl : l ≤ r) :
    (gaussianReal 0 v).real (Icc l r) ≤ (√(2*π*c))⁻¹ * (r-l) := by
  have hv' : 0 < (v:ℝ) := hc.trans_le hv
  have hv₀ : v ≠ 0 := by exact_mod_cast hv'.ne'
  have hb (x) : gaussianPDFReal 0 v x ≤ (√(2*π*c))⁻¹ := by
    rw [gaussianPDFReal]
    refine (mul_le_of_le_one_right (by positivity) (exp_le_one_iff.mpr
      (div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)))).trans ?_
    rw [← one_div,← one_div]
    exact one_div_le_one_div_of_le (by positivity)
      (sqrt_le_sqrt (mul_le_mul_of_nonneg_left hv (by positivity)))
  rw [measureReal_def,gaussianReal_apply_eq_integral _ hv₀,
    ENNReal.toReal_ofReal (integral_nonneg (fun _ => gaussianPDFReal_nonneg ..))]
  have hi : IntegrableOn (fun _ => (√(2*π*c))⁻¹) (Icc l r) volume :=
    integrableOn_const measure_Icc_lt_top.ne
  have h := setIntegral_mono_on (integrable_gaussianPDFReal 0 v).integrableOn hi measurableSet_Icc
    (fun x _ => hb x)
  rw [setIntegral_const,smul_eq_mul,Real.volume_real_Icc,max_eq_left (sub_nonneg.mpr hl),
    mul_comm] at h
  exact h

private theorem energy_unit_projection :
    ∃ C : ℝ, 0 < C ∧ ∀ u : Point d, ‖u‖ = 1 → ∀ l r : ℝ, l ≤ r →
      M.proposal.real {g | ⟪u,g⟫ ∈ Icc l r} ≤ C * (r-l) := by
  obtain ⟨c,hc,hv⟩ := energy_projection_floor M
  refine ⟨(√(2*π*c))⁻¹,by positivity,?_⟩
  intro u hu l r hl
  let L := innerSL ℝ u
  let Q := multivariateGaussian (0 : Point d) M.S
  have hm : (Q.map L).real (Icc l r) ≤ (√(2*π*c))⁻¹ * (r-l) := by
    rw [IsGaussian.map_eq_gaussianReal,L.integral_comp_id_comm IsGaussian.integrable_id]
    unfold Q
    rw [integral_id_multivariateGaussian,map_zero]
    exact energy_interval hc ((hv u hu).trans (Real.le_coe_toNNReal _)) hl
  rw [map_measureReal_apply L.continuous.measurable measurableSet_Icc] at hm
  exact hm

/-- Uniform interval bound for every nonzero projection vector. -/
theorem time_energy_projection :
    ∃ C : ℝ, 0 < C ∧ ∀ x : Point d, 0 < ‖x‖ → ∀ l r : ℝ, l ≤ r →
      M.proposal.real {g | ⟪x,g⟫ ∈ Icc l r} ≤ C * (r-l) / ‖x‖ := by
  obtain ⟨C,hC,h⟩ := energy_unit_projection M
  refine ⟨C,hC,?_⟩
  intro x hx l r hl
  have hi := h (‖x‖⁻¹ • x) (norm_smul_inv_norm (norm_pos_iff.mp hx)) (l/‖x‖) (r/‖x‖)
    (div_le_div_of_nonneg_right hl hx.le)
  rw [← sub_div,← mul_div_assoc] at hi
  refine (measureReal_mono ?_).trans hi
  intro g hg
  rw [mem_ofPred_eq,real_inner_smul_left,inv_mul_eq_div]
  exact ⟨div_le_div_of_nonneg_right hg.1 hx.le,div_le_div_of_nonneg_right hg.2 hx.le⟩

end ParticleReview.Shrinking
