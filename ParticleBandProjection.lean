module

public import ParticleBandDriftBase
public import ParticleLateRank
public import RefreshInnovation
import Mathlib.MeasureTheory.Function.ConditionalExpectation.Basic

/-! # Finite projections of nested strict cuts

The same newborn and the same deletion order enter every coordinate.
The minimum kernel is a Gram matrix of strict indicators. Repeated levels,
signed coefficients and a vanishing projection are allowed.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter Topology Set NestedSampling
namespace ParticleReview.Shrinking
variable {d m : ℕ} (M : Model d) (u w : Fin m → ℝ)

/-- Variance coefficient for a projection of the nested strict cuts. -/
def bandProjectedVar := ∑ i, ∑ j, w i * w j * min (u i) (u j)

/-- The squared profile integral also works for step approximations with signed weights. -/
theorem bandProjectedVar_integral (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) :
    bandProjectedVar u w =
      ∫ y in Ioo (0 : ℝ) 1, (∑ i, w i * (if y < u i then (1:ℝ) else 0))^2 := by
  let μ : Measure ℝ := volume.restrict (Ioo 0 1)
  let f (a : ℝ) := (Iio a).indicator (1 : ℝ → ℝ)
  have hi (a : ℝ) : Integrable (f a) μ :=
    (integrable_const (μ := μ) 1).indicator measurableSet_Iio
  have he (i j) : (∫ y, f (min (u i) (u j)) y ∂μ) = min (u i) (u j) := by
    rw [integral_indicator_one measurableSet_Iio, measureReal_def,
      Measure.restrict_apply measurableSet_Iio, Iio_inter_Ioo,
      min_eq_left ((min_le_left _ _).trans (hu i).2), Real.volume_Ioo, sub_zero,
      ENNReal.toReal_ofReal (le_min (hu i).1.le (hu j).1.le)]
  have ht (y : ℝ) : (∑ i, w i * (if y < u i then (1:ℝ) else 0))^2 =
      ∑ i, ∑ j, w i * w j * f (min (u i) (u j)) y := by
    rw [sq,Finset.sum_mul]
    refine Finset.sum_congr rfl fun i _ => ?_
    rw [Finset.mul_sum]
    refine Finset.sum_congr rfl fun j _ => ?_
    simp only [f,indicator_apply,mem_Iio,lt_min_iff,Pi.one_apply]
    by_cases h : y < u i <;> by_cases h' : y < u j <;> simp [h,h']
  simp_rw [ht]
  rw [integral_finsetSum _ fun i _ =>
    integrable_finsetSum _ fun j _ => (hi (min (u i) (u j))).const_mul (w i * w j)]
  refine Finset.sum_congr rfl fun i _ => ?_
  rw [integral_finsetSum _ fun j _ => (hi (min (u i) (u j))).const_mul (w i * w j)]
  exact Finset.sum_congr rfl fun j _ => by rw [integral_const_mul,he]

theorem bandProjectedVar_nonneg (hu : ∀ i, u i ∈ Ioc (0 : ℝ) 1) :
    0 ≤ bandProjectedVar u w := by
  rw [bandProjectedVar_integral u w hu]
  exact integral_nonneg fun _ => sq_nonneg _

/-- Unscaled innovation at birth k+1 for the projection. -/
def bandProjectedBirth (a : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :=
  ∑ i, w i * (RefreshSchedule.gaussian M).birthInnovation n k (rankMark M (u i * a)) ω

theorem bandProjectedBirth_measurable (a : ℝ) (n k : ℕ) :
    Measurable[completedFiltration M.toSamplerData n (k+1)] (bandProjectedBirth M u w a n k) :=
  Finset.measurable_fun_sum _ fun _ _ =>
    ((RefreshSchedule.gaussian M).measurable_birthInnovation_completed n k _
      (rankMark_measurable M _) ⟨1,rankMark_bound M _⟩).const_mul _

theorem bandProjectedBirth_bound (a : ℝ) (n k : ℕ) (ω : Noise M.toSamplerData n) :
    |bandProjectedBirth M u w a n k ω| ≤ 2 * ∑ i, |w i| := by
  rw [bandProjectedBirth,Finset.mul_sum]
  refine (Finset.abs_sum_le_sum_abs ..).trans (Finset.sum_le_sum fun i _ => ?_)
  rw [abs_mul,mul_comm 2]
  exact mul_le_mul_of_nonneg_left (by simpa using
    (RefreshSchedule.gaussian M).abs_birthInnovation_le n k _ (rankMark_bound M (u i * a)) ω)
    (abs_nonneg _)

theorem bandProjectedBirth_zero (a : ℝ) (n k : ℕ) :
    (runLaw M.toSamplerData n)[bandProjectedBirth M u w a n k |
      deletionSigma M.toSamplerData n k] =ᵐ[runLaw M.toSamplerData n] 0 := by
  let S := RefreshSchedule.gaussian M
  let X i := S.birthInnovation n k (rankMark M (u i * a))
  let μ := runLaw M.toSamplerData n
  let F := deletionSigma M.toSamplerData n k
  have hi i : Integrable (w i • X i) μ :=
    (S.integrable_birthInnovation n k _ (rankMark_measurable M _) ⟨1,rankMark_bound M _⟩).const_mul _
  have hz i : μ[w i • X i | F] =ᵐ[μ] 0 := by
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [S.condExp_birthInnovation_deletion n k _ (rankMark_measurable M (u i * a))
      ⟨1,rankMark_bound M _⟩] with ω hω
    exact (congrArg (w i * ·) hω).trans (mul_zero _)
  have he : bandProjectedBirth M u w a n k = ∑ i, w i • X i := by
    funext ω
    simp [bandProjectedBirth,X,S]
  rw [he]
  refine (condExp_finsetSum (fun i (_ : i ∈ Finset.univ) => hi i) F).trans ?_
  filter_upwards [ae_all_iff.mpr hz] with ω hω
  simp only [Finset.sum_apply,hω,Pi.zero_apply,Finset.sum_const_zero]

/-- For each pair, conditioning on the fresh deletion order leaves exactly
the predictor for the intersection less the product of the predictors. -/
theorem band_birth_cov (a b : ℝ) (n k : ℕ) :
    let S := RefreshSchedule.gaussian M
    let μ := runLaw M.toSamplerData n
    μ[S.birthInnovation n k (rankMark M a) * S.birthInnovation n k (rankMark M b) |
      deletionSigma M.toSamplerData n k] =ᵐ[μ] fun ω =>
      bandPrediction M (min a b) n ω k - bandPrediction M a n ω k * bandPrediction M b n ω k := by
  intro S μ
  have he : rankMark M a * rankMark M b = rankMark M (min a b) := by
    funext y
    simp only [Pi.mul_apply,rankMark,cutTest,lt_min_iff]
    by_cases h : M.mass y < a <;> by_cases h' : M.mass y < b <;> simp [h,h']
  refine (S.condExp_birthInnovation_mul n k _ _ (rankMark_measurable M a)
    (rankMark_measurable M b) ⟨1,rankMark_bound M _⟩ ⟨1,rankMark_bound M _⟩).trans ?_
  apply EventuallyEq.of_eq
  funext ω
  simp only [RefreshSchedule.birthPredictableCov,he,bandPrediction,S]

/-- Expand the deletion-history conditional variance before estimating any terms. -/
theorem bandProjectedBirth_sq (a : ℝ) (n k : ℕ) :
    let μ := runLaw M.toSamplerData n
    let Y := bandProjectedBirth M u w a n k
    let P := fun v ω => bandPrediction M v n ω k
    μ[Y * Y | deletionSigma M.toSamplerData n k] =ᵐ[μ] fun ω =>
      ∑ i, ∑ j, w i * w j * (P (min (u i * a) (u j * a)) ω - P (u i * a) ω * P (u j * a) ω) := by
  intro μ Y P
  let S := RefreshSchedule.gaussian M
  let X i := S.birthInnovation n k (rankMark M (u i * a))
  let F := deletionSigma M.toSamplerData n k
  let G i j := (w i * w j) • (X i * X j)
  have hlin : Y * Y = ∑ i, ∑ j, G i j := by
    ext ω
    simp only [Pi.mul_apply, Y, bandProjectedBirth, Finset.sum_mul, Finset.mul_sum,
      Finset.sum_apply, G, Pi.smul_apply, smul_eq_mul, X, S]
    exact Finset.sum_congr rfl fun i _ => Finset.sum_congr rfl fun j _ => by ring
  have hi i j : Integrable (G i j) μ :=
    (S.integrable_birthInnovation_mul n k k _ _ (rankMark_measurable M (u i * a))
      (rankMark_measurable M (u j * a)) ⟨1,rankMark_bound M _⟩ ⟨1,rankMark_bound M _⟩).const_mul _
  have hc i j : μ[G i j | F] =ᵐ[μ] fun ω => w i * w j *
      (P (min (u i * a) (u j * a)) ω - P (u i * a) ω * P (u j * a) ω) := by
    refine (condExp_smul _ _ _).trans ?_
    filter_upwards [band_birth_cov M (u i * a) (u j * a) n k] with ω hω
    exact congrArg (w i * w j * ·) hω
  have hr i := condExp_finsetSum (fun j (_ : j ∈ Finset.univ) => hi i j) F
  rw [hlin]
  filter_upwards [condExp_finsetSum (fun i (_ : i ∈ Finset.univ) =>
    integrable_finsetSum' _ fun j _ => hi i j) F,
    ae_all_iff.mpr hr, ae_all_iff.mpr (fun i => ae_all_iff.mpr (hc i))] with ω h₁ h₂ h₃
  simpa only [Finset.sum_apply] using
    h₁.trans (by simp only [Finset.sum_apply, h₂, h₃])

end ParticleReview.Shrinking
