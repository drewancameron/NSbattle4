module

public import ParticleScaleRejection
import all ParticleScaleRejection
public import ParticleAdaptiveScale

/-! # A uniform rejection floor under a lower covariance bound

A single standard normal draw couples all admissible proposals. Its
isotropic image gives a lower bound on the length of each increment.
Only the lower spectral bound and the late live diameter enter. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling Set Matrix
open scoped MatrixOrder Matrix.Norms.L2Operator RealInnerProductSpace
namespace ParticleReview
variable {d : ℕ}

private theorem sqrt_energy {B : Matrix (Fin d) (Fin d) ℝ} (hB : 0 ≤ B) (z : Point d) :
    ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) z‖^2 =
      star z.ofLp ⬝ᵥ B *ᵥ z.ofLp := by
  let W := toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B)
  have he : ContinuousLinearMap.adjoint W = W := by
    rw [← ContinuousLinearMap.star_eq_adjoint]
    unfold W
    rw [← map_star,Matrix.star_eq_conjTranspose,
      (CFC.sqrt_nonneg B).posSemidef.isHermitian.eq]
  change ‖W z‖^2 = _
  rw [← real_inner_self_eq_norm_sq,← ContinuousLinearMap.adjoint_inner_left,he]
  change ⟪(W * W) z, z⟫ = _
  unfold W
  rw [← map_mul,CFC.sqrt_mul_sqrt_self _ hB,EuclideanSpace.inner_eq_star_dotProduct]
  simp only [star_trivial]
  rfl

private theorem increment_lower {B : Matrix (Fin d) (Fin d) ℝ} {s c : ℝ}
    (hc : 0 < c) (hB : (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B)
    (z : Point d) :
    Real.sqrt c * Real.exp (-s / (d:ℝ)) * ‖z‖ ≤ ‖toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) z‖ := by
  have h : scaleCovariance d (Real.sqrt c) s ≤ B := by
    rwa [scaleCovariance_eq,Real.sq_sqrt hc.le]
  have ha : 0 ≤ scaleCovariance d (Real.sqrt c) s :=
    (Matrix.PosSemidef.one.smul (sq_nonneg _)).nonneg
  have hv := (Matrix.le_iff.mp h).dotProduct_mulVec_nonneg z.ofLp
  rw [sub_mulVec,dotProduct_sub,sub_nonneg,← sqrt_energy ha,← sqrt_energy (ha.trans h),
    sqrt_scaleCovariance d (Real.sqrt_nonneg c),map_smul,map_one] at hv
  change ‖(Real.sqrt c * Real.exp (-s / (d:ℝ))) • z‖^2 ≤ _ at hv
  rw [norm_smul,Real.norm_eq_abs,abs_of_nonneg (by positivity)] at hv
  exact le_of_sq_le_sq hv (norm_nonneg _)

private theorem matrix_escape_le (M : Model d) {c D s : ℝ} (hc : 0 < c)
    {B : Matrix (Fin d) (Fin d) ℝ}
    (hB : (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B)
    (hd : ∀ x y : Point d, M.mass x < r s → M.mass y < r s →
      ‖x - y‖ ≤ D * Real.exp (-s / (d:ℝ)))
    (x : Point d) (hx : M.mass x < r s) :
    (∫ z : Point d, if D < Real.sqrt c * ‖z‖ then (1:ℝ) else 0 ∂stdGaussian (Point d)) ≤
      1 - ∫ z, massAcceptance M (r s) x (x+z) ∂multivariateGaussian 0 B := by
  let R := Real.exp (-s / (d:ℝ))
  have hR : 0 < R := Real.exp_pos _
  let T : Point d → Point d := fun z => 0 + toEuclideanCLM (𝕜 := ℝ) (CFC.sqrt B) z
  let α := fun z => massAcceptance M (r s) x (x+z)
  have ht : Measurable T := by unfold T; fun_prop
  have hm : Measurable α := by
    have hy : Measurable (fun z => x+z) := measurable_const_add _
    exact Measurable.ite (measurableSet_lt (M.measurable_mass.comp hy) measurable_const)
      (measurable_const.min ((M.p_smooth.continuous.measurable.comp hy).div_const _)) measurable_const
  have ha (z) : α (T z) ∈ Icc 0 1 := massAcceptance_mem_Icc ..
  have hi : Integrable (fun z => α (T z)) (stdGaussian (Point d)) :=
    .of_bound (hm.comp ht).aestronglyMeasurable 1
      (ae_of_all _ fun z => by rw [Real.norm_eq_abs,abs_of_nonneg (ha z).1]; exact (ha z).2)
  change _ ≤ 1 - ∫ z, α z ∂(stdGaussian (Point d)).map T
  rw [integral_map ht.aemeasurable hm.aestronglyMeasurable]
  have he : (1:ℝ) = ∫ _ : Point d, (1:ℝ) ∂stdGaussian (Point d) := by simp
  conv_rhs => rw [he,← integral_sub (integrable_const _) hi]
  apply integral_mono_of_nonneg _ ((integrable_const _).sub hi)
  · refine ae_of_all _ fun z => ?_
    change (if D < Real.sqrt c * ‖z‖ then (1:ℝ) else 0) ≤ 1 - α (T z)
    split
    · rename_i h
      have hlong : D * R < ‖T z‖ := by
        unfold T
        rw [zero_add]
        apply lt_of_lt_of_le _ (increment_lower hc hB z)
        rw [mul_right_comm (Real.sqrt c)]
        exact mul_lt_mul_of_pos_right h hR
      have ho : ¬ M.mass (x + T z) < r s := fun hy =>
        hlong.not_ge (by simpa using hd (x+T z) x hy hx)
      simp [α,massAcceptance,ho]
    · exact sub_nonneg.mpr (ha z).2
  · exact ae_of_all _ fun z => by dsimp; split <;> simp

/-- Each lower spectral constant c > 0 gives a positive floor on the
single-attempt rejection probability over all admissible covariances,
late levels and live seeds. -/
theorem matrixRejects (M : Model d) {c : ℝ} (hc : 0 < c) :
    ∃ δ ∈ Ioo (0:ℝ) 1, ∀ᶠ s : ℝ in atTop,
      ∀ B : Matrix (Fin d) (Fin d) ℝ, (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B →
      ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂multivariateGaussian 0 B := by
  obtain ⟨D,hD,h⟩ := scaleDiameter M
  have hp := scale_escape_pos M.dim (Real.sqrt_pos.mpr hc) hD
  refine ⟨min _ (1/2),⟨lt_min hp (by norm_num),
    lt_of_le_of_lt (min_le_right _ _) (by norm_num)⟩,?_⟩
  filter_upwards [h] with s hs
  exact fun B hB x hx => (min_le_left _ _).trans (matrix_escape_le M hc hB hs x hx)

/-- Any prescribed rejection floor below one holds for every sufficiently
large fixed scale multiplier, uniformly on all sufficiently late cuts. -/
theorem matrixRejects_large (M : Model d) {δ : ℝ} (hδ : δ ∈ Ioo (0:ℝ) 1) :
    ∀ᶠ c : ℝ in atTop, ∀ᶠ s : ℝ in atTop,
      ∀ B : Matrix (Fin d) (Fin d) ℝ, (Real.exp (-2*s/d) * c) • (1 : Matrix (Fin d) (Fin d) ℝ) ≤ B →
      ∀ x, M.mass x < r s →
      δ ≤ 1 - ∫ z, massAcceptance M (r s) x (x+z) ∂multivariateGaussian 0 B := by
  obtain ⟨D,_,h⟩ := scaleDiameter M
  filter_upwards [eventually_gt_atTop 0,
    ((scaleNormal_escape M.dim D).comp Real.tendsto_sqrt_atTop).eventually (lt_mem_nhds hδ.2)] with c hc hesc
  filter_upwards [h] with s hs
  exact fun B hB x hx => hesc.le.trans (matrix_escape_le M hc hB hs x hx)

end ParticleReview
