module

public import ParticleScaleKernel
public import ParticleScaleGeometry
import all EvidenceProposalDensity
import Mathlib.MeasureTheory.Measure.Haar.NormedSpace
import Mathlib.MeasureTheory.Integral.DominatedConvergence

/-! # Adaptation B. Gaussian mass at the sublevel scale

The lower estimate tests a translated increment in the diameter ball.
In standard coordinates the ball has fixed radius D/σ. The probability
outside it tends to one as σ grows. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Set Filter Metric NestedSampling
open scoped Topology
namespace ParticleReview
variable {d : ℕ}

private def stdDensity (z : Point d) := ∏ i, gaussianPDFReal 0 1 (z i)

private theorem stdDensity_pos (z : Point d) : 0 < stdDensity z :=
  Finset.prod_pos fun _ _ => gaussianPDFReal_pos _ _ _ one_ne_zero

private theorem stdDensity_continuous : Continuous (stdDensity (d := d)) := by
  apply continuous_finsetProd
  intro i _
  have h := PiLp.continuous_apply 2 (fun _ : Fin d => ℝ) i
  unfold gaussianPDFReal
  fun_prop

private theorem std_density (d : ℕ) :
    stdGaussian (Point d) = volume.withDensity
      (fun z : Point d => ENNReal.ofReal (stdDensity z)) := by
  rw [SamplerData.normal_std]
  congr 1
  funext z
  rw [stdDensity,ENNReal.ofReal_prod_of_nonneg (fun _ _ => gaussianPDFReal_nonneg ..)]
  rfl

/-- Any nonnegative test supported in the diameter ball and dominated
by the one-step payoff can be integrated against a uniform density floor.
The constant depends on D, d and σ but is independent of time. -/
theorem scaleNormal_lower (hd : 0 < d) {σ D : ℝ} (hσ : 0 < σ) (hD : 0 < D) :
    ∃ c : ℝ, 0 < c ∧ ∀ s : ℝ, ∀ f g : Point d → ℝ,
      Integrable f (scaleNormal d σ s) → (∀ z, 0 ≤ g z) → (∀ z, g z ≤ f z) →
      (∀ z, D * Real.exp (-s / (d:ℝ)) < ‖z‖ → g z = 0) →
      c / r s * (∫ z, g z) ≤ ∫ z, f z ∂scaleNormal d σ s := by
  obtain ⟨w,_,hw⟩ := (isCompact_closedBall (0 : Point d) (D/σ)).exists_isMinOn
    (nonempty_closedBall.mpr (div_pos hD hσ).le) stdDensity_continuous.continuousOn
  refine ⟨stdDensity w / σ^d,div_pos (stdDensity_pos w) (pow_pos hσ _),?_⟩
  intro s f g hf hg hgf hzero
  let R := Real.exp (-s / (d:ℝ))
  have hR : 0 < R := Real.exp_pos _
  let T : Point d → Point d := fun z => (σ*R) • z
  have hm : Measurable T := by unfold T; fun_prop
  change Integrable f ((stdGaussian (Point d)).map T) at hf
  change _ ≤ ∫ z, f z ∂(stdGaussian (Point d)).map T
  rw [integral_map hm.aemeasurable hf.aestronglyMeasurable]
  have hi := hf.comp_measurable hm
  rw [std_density] at hi ⊢
  have hq := stdDensity_continuous (d := d) |>.measurable.ennreal_ofReal
  have hfin := ae_of_all (volume : Measure (Point d)) fun z =>
    (show ENNReal.ofReal (stdDensity z) < ⊤ from ENNReal.ofReal_lt_top)
  rw [integral_withDensity_eq_integral_toReal_smul hq hfin]
  rw [integrable_withDensity_iff_integrable_smul' hq hfin] at hi
  calc
    _ = ∫ z, stdDensity w * g (T z) := by
      unfold T
      rw [integral_const_mul,Measure.integral_comp_smul_of_nonneg volume g (σ*R)
        (hR := (mul_pos hσ hR).le),smul_eq_mul,finrank_euclideanSpace_fin,mul_pow,
        show R^d = r s from scale_exp_pow hd s]
      ring
    _ ≤ _ := by
      apply integral_mono_of_nonneg
        (ae_of_all _ fun z => mul_nonneg (stdDensity_pos w).le (hg (T z))) hi
      refine ae_of_all _ fun z => ?_
      change stdDensity w * g (T z) ≤ (ENNReal.ofReal (stdDensity z)).toReal • f (T z)
      rw [ENNReal.toReal_ofReal (stdDensity_pos _).le,smul_eq_mul]
      by_cases hz : ‖z‖ ≤ D/σ
      · exact mul_le_mul (hw (show z ∈ closedBall 0 (D/σ) by simpa using hz))
          (hgf _) (hg _) (stdDensity_pos _).le
      · have hdist : D * R < ‖T z‖ := by
          rw [show T z = (σ*R) • z from rfl,norm_smul,Real.norm_eq_abs,
            abs_of_pos (mul_pos hσ hR),mul_right_comm]
          exact mul_lt_mul_of_pos_right ((div_lt_iff₀' hσ).mp (lt_of_not_ge hz)) hR
        rw [hzero _ hdist,mul_zero]
        exact mul_nonneg (stdDensity_pos _).le ((hg _).trans (hgf _))

/-- Probability of a standard draw whose scaled distance exceeds D.
Only the absence of an atom at the origin enters the limit. -/
theorem scaleNormal_escape (hd : 2 ≤ d) (D : ℝ) :
    Tendsto (fun σ : ℝ => ∫ z : Point d, if D < σ * ‖z‖ then (1 : ℝ) else 0
      ∂stdGaussian (Point d)) atTop (𝓝 1) := by
  let : Nontrivial (Fin d) := Fin.nontrivial_iff_two_le.mpr hd
  have hz : ∀ᵐ z ∂stdGaussian (Point d), z ≠ 0 := by
    rw [SamplerData.normal_std]
    exact ae_iff.mpr (by simp)
  have he : (1:ℝ) = ∫ _ : Point d, (1:ℝ) ∂stdGaussian (Point d) := by simp
  conv_rhs => rw [he]
  apply tendsto_integral_filter_of_dominated_convergence (fun _ => (1:ℝ))
  · exact Eventually.of_forall fun σ =>
      (Measurable.ite (measurableSet_lt measurable_const
        (measurable_const.mul measurable_norm)) measurable_const measurable_const).aestronglyMeasurable
  · exact Eventually.of_forall fun σ => ae_of_all _ fun z => by split <;> simp
  · exact integrable_const _
  · filter_upwards [hz] with z hne
    refine tendsto_const_nhds.congr' ?_
    filter_upwards [eventually_gt_atTop (D / ‖z‖)] with σ hσ
    exact (ite_eq_left ((div_lt_iff₀ (norm_pos_iff.mpr hne)).mp hσ)).symm

end ParticleReview
