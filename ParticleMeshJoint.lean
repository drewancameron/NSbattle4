module

public import BirthCharacteristic
import Mathlib.Analysis.SpecialFunctions.Trigonometric.Bounds

/-! # Joint comparison with an evolving bounded test

The conditional drift of the test uses the history including the fresh deletion
order. The quadratic variation of the driving noise uses the completed past.
The product of the two increments costs at most the expected total variation
of the test times the largest absolute phase increment.
-/

@[expose] public section
noncomputable section
open MeasureTheory Filter NestedSampling
namespace ParticleReview.Shrinking

section
variable {Ω : Type*} [mΩ : MeasurableSpace Ω] {μ : Measure Ω} [IsProbabilityMeasure μ]

private theorem predictable_integral {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {A Y : Ω → ℂ} (hA : Measurable[m] A) (bA : ∀ ω, ‖A ω‖ ≤ 1)
    (iY : Integrable Y μ) (z : ℂ) :
    ‖(∫ ω, A ω * Y ω ∂μ) - (∫ ω, A ω ∂μ) * z‖ ≤
      ∫ ω, ‖μ[Y | m] ω - z‖ ∂μ := by
  have h : AEStronglyMeasurable[mΩ] A μ := (hA.mono hm le_rfl).aestronglyMeasurable
  have iA : Integrable A μ := .of_bound h 1 (ae_of_all _ bA)
  have iAY : Integrable (A * Y) μ := iY.bdd_mul h (ae_of_all _ bA)
  have he : μ[A * Y | m] =ᵐ[μ] A * μ[Y | m] :=
    condExp_bilin_of_stronglyMeasurable_left (ContinuousLinearMap.mul ℝ ℂ)
      hA.stronglyMeasurable iAY iY
  have hp : (∫ ω, A ω * Y ω ∂μ) = ∫ ω, A ω * μ[Y | m] ω ∂μ :=
    (integral_condExp (f := A * Y) (μ := μ) hm).symm.trans (integral_congr_ae he)
  have iC : Integrable μ[Y | m] μ := integrable_condExp
  have iAC : Integrable (fun ω => A ω * μ[Y | m] ω) μ := integrable_condExp.congr he
  rw [hp, ← integral_mul_const, ← integral_sub iAC (iA.mul_const _)]
  refine (norm_integral_le_integral_norm _).trans
    (integral_mono (iAC.sub (iA.mul_const _)).norm (iC.sub (integrable_const _)).norm ?_)
  intro ω
  simp only [← mul_sub, norm_mul]
  exact mul_le_of_le_one_left (norm_nonneg _) (bA ω)

/-- One replacement with a possibly random multiplier measurable at deletion. -/
theorem mesh_increment_error {m : MeasurableSpace Ω} (hm : m ≤ mΩ)
    {W Y Δ : Ω → ℂ} (hW : Measurable[m] W) (bW : ∀ ω, ‖W ω‖ ≤ 1)
    (hY : Measurable[mΩ] Y) (iΔ : Integrable Δ μ) {r : ℝ} (br : ∀ ω, ‖Y ω - 1‖ ≤ r) :
    ‖∫ ω, W ω * Δ ω * Y ω ∂μ‖ ≤
      (∫ ω, ‖μ[Δ | m] ω‖ ∂μ) + r * ∫ ω, ‖Δ ω‖ ∂μ := by
  have h₁ : ‖∫ ω, W ω * Δ ω ∂μ‖ ≤ ∫ ω, ‖μ[Δ | m] ω‖ ∂μ := by
    simpa only [mul_zero, sub_zero] using predictable_integral (mΩ := mΩ) hm hW bW iΔ 0
  have hi : Integrable (fun ω => W ω * Δ ω) μ :=
    iΔ.bdd_mul (hW.mono hm le_rfl).aestronglyMeasurable (ae_of_all _ bW)
  have hi' : Integrable (fun ω => (Y ω - 1) * (W ω * Δ ω)) μ :=
    hi.bdd_mul (hY.sub_const _).aestronglyMeasurable (ae_of_all _ br)
  simp_rw [show ∀ ω, W ω * Δ ω * Y ω =
    W ω * Δ ω + (Y ω - 1) * (W ω * Δ ω) from fun ω => by ring]
  rw [integral_add hi hi', ← integral_const_mul]
  refine (norm_add_le ..).trans (add_le_add h₁ ((norm_integral_le_integral_norm _).trans
    (integral_mono hi'.norm (iΔ.norm.const_mul _) ?_)))
  intro ω
  simp only [norm_mul]
  exact mul_le_mul (br ω) (mul_le_of_le_one_left (norm_nonneg _) (bW ω))
    (by positivity) ((norm_nonneg _).trans (br ω))

end

variable {d : ℕ}

/-- Sum of the absolute conditional drifts, including the fresh order. -/
def meshDrift (D : SamplerData d) (n K : ℕ) (L : ℕ → Noise D n → ℂ) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ ω, ‖(runLaw D n)[L (k+1) - L k | deletionSigma D n k] ω‖ ∂runLaw D n

/-- Expected total variation, counting every update of the test. -/
def meshVariation (D : SamplerData d) (n K : ℕ) (L : ℕ → Noise D n → ℂ) : ℝ :=
  ∑ k ∈ Finset.range K, ∫ ω, ‖(L (k+1) - L k) ω‖ ∂runLaw D n

theorem mesh_product_error (D : SamplerData d) (n K : ℕ)
    (L : ℕ → Noise D n → ℂ) (hL : ∀ k, Measurable[completedFiltration D n k] (L k))
    (bL : ∀ k ω, ‖L k ω‖ ≤ 1)
    (Y : ℕ → Noise D n → ℂ) (hY : ∀ k, Measurable[completedFiltration D n (k+1)] (Y k))
    (bY : ∀ k ω, ‖Y k ω‖ ≤ 1) {r : ℝ} (br : ∀ k ω, ‖Y k ω - 1‖ ≤ r)
    (z : ℕ → ℂ) (bz : ∀ k, ‖z k‖ ≤ 1) :
    let μ := runLaw D n
    let F := completedFiltration D n
    ‖(∫ ω, L K ω * ∏ k ∈ Finset.range K, Y k ω ∂μ) -
      (∫ ω, L 0 ω ∂μ) * ∏ k ∈ Finset.range K, z k‖ ≤
      meshDrift D n K L + r * meshVariation D n K L +
      ∑ k ∈ Finset.range K, ∫ ω, ‖μ[Y k | F k] ω - z k‖ ∂μ := by
  intro μ F
  let P (k : ℕ) (ω : Noise D n) := ∏ j ∈ Finset.range k, Y j ω
  let W (k : ℕ) (ω : Noise D n) := L k ω * P k ω
  have hP k : Measurable[F k] (P k) :=
    Finset.measurable_prod _ fun j hj => (hY j).mono (F.mono (Finset.mem_range.mp hj)) le_rfl
  have bP k ω : ‖P k ω‖ ≤ 1 := by
    simp only [P, norm_prod]
    exact Finset.prod_le_one₀ (fun _ _ => norm_nonneg _) (fun j _ => bY j ω)
  have hW k : Measurable[F k] (W k) := (hL k).mul (hP k)
  have bW k ω : ‖W k ω‖ ≤ 1 := by
    rw [show W k ω = L k ω * P k ω from rfl, norm_mul]
    exact (mul_le_of_le_one_left (norm_nonneg _) (bL k ω)).trans (bP k ω)
  have iL k : Integrable (L k) μ := .of_bound
    ((hL k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ (bL k))
  have iY k : Integrable (Y k) μ := .of_bound
    ((hY k).mono (F.le _) le_rfl).aestronglyMeasurable 1 (ae_of_all _ (bY k))
  change ‖(∫ ω, W K ω ∂μ) - _‖ ≤ _
  induction K with
  | zero => simp [W, P, meshDrift, meshVariation]
  | succ k ih =>
    let Δ := L (k+1) - L k
    have h := mesh_increment_error ((deletionSigma_le_completed_succ D n k).trans (F.le _))
      ((hP k).mono (completed_le_deletionSigma D n k) le_rfl) (bP k)
      ((hY k).mono (F.le _) le_rfl) ((iL (k+1)).sub (iL k)) (br k)
    have hh := predictable_integral (F.le k) (hW k) (bW k) (iY k) (z k)
    have he (ω) : W (k+1) ω = P k ω * Δ ω * Y k ω + W k ω * Y k ω := by
      simp only [W, P, Δ, Finset.prod_range_succ, Pi.sub_apply]
      ring
    have hi : Integrable (fun ω => W k ω * Y k ω) μ :=
      (iY k).bdd_mul ((hW k).mono (F.le _) le_rfl).aestronglyMeasurable (ae_of_all _ (bW k))
    have hi' : Integrable (fun ω => P k ω * Δ ω * Y k ω) μ := by
      apply Integrable.of_bound (C := 2)
      · exact ((((hP k).mono (F.le _) le_rfl).aestronglyMeasurable.mul
          ((iL (k+1)).sub (iL k)).aestronglyMeasurable).mul (iY k).aestronglyMeasurable)
      refine ae_of_all _ fun ω => ?_
      rw [norm_mul, norm_mul]
      refine (mul_le_of_le_one_right (by positivity) (bY k ω)).trans
        ((mul_le_of_le_one_left (norm_nonneg _) (bP k ω)).trans ?_)
      exact (norm_sub_le ..).trans ((add_le_add (bL (k+1) ω) (bL k ω)).trans_eq (by norm_num))
    simp_rw [he]
    rw [integral_add hi' hi, Finset.prod_range_succ, ← mul_assoc]
    refine (norm_sub_le_norm_sub_add_norm_sub _ ((∫ ω, W k ω ∂μ) * z k) _).trans ?_
    rw [← sub_mul, norm_mul, add_sub_assoc]
    have ht := (norm_add_le ..).trans (add_le_add h hh)
    have hu := (mul_le_of_le_one_right (norm_nonneg _) (bz k)).trans ih
    refine (add_le_add ht hu).trans_eq ?_
    simp only [meshDrift, meshVariation, Finset.sum_range_succ, μ, F]
    ring

end ParticleReview.Shrinking
