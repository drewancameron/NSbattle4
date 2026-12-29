module

public import ParticleTimeEnergyGrowth
public import ParticleTimeEnergyShell
import Mathlib.Probability.Distributions.Gaussian.Fernique

/-! # Energy estimates after an invertible linear transformation

The transformed Gaussian increment has covariance A S Aᵀ in the new
coordinates. The operator norm of the inverse transformation bounds
every ellipsoidal sublevel by an ordinary ball.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Real Filter Set NestedSampling Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) (L : Point d ≃L[ℝ] Point d)

/-- Invertible changes of coordinates preserve nondegeneracy of the
centred Gaussian proposal. -/
private theorem energy_linear_law :
    ∃ B : Matrix (Fin d) (Fin d) ℝ, B.PosDef ∧
      M.proposal.map L = multivariateGaussian 0 B := by
  let T := Matrix.toEuclideanCLM (𝕜 := ℝ) (n := Fin d)
  let A := T.symm L.toContinuousLinearMap
  have hA : T A = L.toContinuousLinearMap := T.apply_symm_apply _
  have hu : IsUnit A := by
    have hL : IsUnit L.toContinuousLinearMap :=
      ⟨(ContinuousLinearEquiv.unitsEquiv ℝ _).symm L,rfl⟩
    exact hL.map T.symm.toRingEquiv
  have hB := M.S_pos.mul_mul_conjTranspose_same (Matrix.vecMul_injective_of_isUnit hu)
  refine ⟨A * M.S * Aᴴ,hB,?_⟩
  change (multivariateGaussian (0 : Point d) M.S).map L.toContinuousLinearMap = _
  apply IsGaussian.ext
  · simp only [id_eq, integral_id_multivariateGaussian]
    rw [ContinuousLinearMap.integral_id_map,integral_id_multivariateGaussian,map_zero]
    exact IsGaussian.integrable_id
  ext u v
  rw [covarianceBilin_map IsGaussian.memLp_two_id,
    covarianceBilin_multivariateGaussian M.S_pos.posSemidef,
    covarianceBilin_multivariateGaussian hB.posSemidef,
    ← Matrix.inner_toEuclideanCLM,← Matrix.inner_toEuclideanCLM]
  change ⟪L.toContinuousLinearMap.adjoint u,T M.S (L.toContinuousLinearMap.adjoint v)⟫ =
    ⟪u,T (A * M.S * star A) v⟫
  rw [map_mul,map_mul,map_star,hA,ContinuousLinearMap.adjoint_inner_left]
  rfl

/-- Any invertible affine change of energy coordinates has the same
shell decay exponent on √e as in the spherical estimate. -/
theorem time_energy_linear_shell (z : Point d) :
    ∃ C b : ℝ, 0 < C ∧ 0 < b ∧ ∀ (e w : ℝ), 1 ≤ e → 1 ≤ w → w ≤ e/2 →
      ∀ x : Point d, M.proposal.real {g | ‖L (x + g - z)‖^2 ∈ Icc (e-w) (e+w)} ≤
        C*w/(Real.sqrt e)^b := by
  obtain ⟨B,hB,hl⟩ := energy_linear_law M L
  let M' : Model d := {M with S := B, S_pos := hB}
  have hm : M.proposal.map L = M'.proposal := hl
  obtain ⟨C,hC,h⟩ := time_energy_shell_half M' one_pos (L z)
  refine ⟨C,1/2,hC,by norm_num,?_⟩
  intro e w he hw hw' x
  have h' := h e w he hw hw' (L x)
  have hmeas : MeasurableSet {g | (1:ℝ) * ‖L x + g - L z‖^2 ∈ Icc (e-w) (e+w)} :=
    (show Measurable (fun g => (1:ℝ) * ‖L x + g - L z‖^2) by fun_prop) measurableSet_Icc
  rw [← hm,map_measureReal_apply L.continuous.measurable hmeas] at h'
  simpa only [Set.preimage_ofPred_eq,map_sub,map_add,one_mul] using h'

/-- The inverse transformation gives a spherical upper bound on the
volumes of all the quadratic sublevels. -/
theorem time_energy_linear_growth (z : Point d) :
    ∀ B : ℝ, 0 < B → ∃ F : ℝ, 0 < F ∧ ∀ᶠ n in atTop,
      volume {x | ‖L (x-z)‖^2 ≤ 3 * exp (B * population n)} ≠ ⊤ ∧
      volume.real {x | ‖L (x-z)‖^2 ≤ 3 * exp (B * population n)} ≤ exp (F * population n) := by
  intro B hB
  let K := ‖L.symm.toContinuousLinearMap‖+1
  have hK : 0 < K := by unfold K; positivity
  have h (y : Point d) : ‖y‖ ≤ K*‖L y‖ := by
    have hu := L.symm.toContinuousLinearMap.le_opNorm (L y)
    rw [ContinuousLinearEquiv.coe_coe,L.symm_apply_apply] at hu
    exact hu.trans (mul_le_mul_of_nonneg_right (le_add_of_nonneg_right zero_le_one)
      (norm_nonneg _))
  obtain ⟨F,hF,hf⟩ := time_energy_growth (show 0 < (K^2)⁻¹ by positivity) z B hB
  refine ⟨F,hF,?_⟩
  filter_upwards [hf] with n hn
  have hs : {x | ‖L (x-z)‖^2 ≤ 3 * exp (B * population n)} ⊆
      {x | (K^2)⁻¹ * ‖x-z‖^2 ≤ 3 * exp (B * population n)} := by
    intro x hx
    have hh := pow_le_pow_left₀ (norm_nonneg _) (h (x-z)) 2
    rw [mul_pow] at hh
    exact (inv_mul_le_iff₀ (sq_pos_of_pos hK)).mpr
      (hh.trans (mul_le_mul_of_nonneg_left hx (sq_nonneg _)))
  exact ⟨measure_ne_top_of_subset hs hn.1,(measureReal_mono hs hn.1).trans hn.2⟩

end ParticleReview.Shrinking
