module

public import ParticleAdaptivePathMoments
import MovingCutTimeModulus

/-! # Bias and covariance of the interpolated historical record

G5.69 for fixed records on both rows. A strict terminal unit cut connects
the actual record variance at fixed b with the deterministic calculation.
The terminal test stays fixed throughout the population limit. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter NestedSampling
open scoped Topology
namespace ParticleReview.AdaptiveRule
variable {d a : ℕ} {M : Model d} {c C H b : ℝ}
variable (S : AdaptiveRule M)

private theorem centeredRecord_memLp (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    MemLp (fun ω => S.centeredRecord n ω t f) 2 (runLaw M.toSamplerData n) :=
  .of_bound (S.measurable_centeredRecord_param n measurable_id measurable_const
    (f := fun _ => f) (hf.comp measurable_snd)).aestronglyMeasurable _
    (ae_of_all _ fun ω => S.abs_centeredRecord_le n ω ht hf bf.choose_spec)

theorem recordAt_memLp_two (n : ℕ) {t : ℝ} (ht : 0 ≤ t)
    {f : Point d → ℝ} (hf : Measurable f) (bf : ∃ B : ℝ, ∀ x, |f x| ≤ B) :
    MemLp (fun ω => S.recordAt n ω t f) 2 (runLaw M.toSamplerData n) := by
  have hN : 0 < population n := by unfold population; positivity
  convert ((S.centeredRecord_memLp n ht hf bf).const_mul (Real.sqrt (population n))⁻¹).add
    (memLp_const (fluidRecordMean M t f)) using 1
  funext ω
  simp [Pi.add_apply, centeredRecord, (Real.sqrt_pos.mpr hN).ne']

variable (κ : ℝ) (hc : 0 < c) (hcC : c ≤ C)
    (hS : S = clippedRule M c C κ ∨ S = oracleRule M c C κ)
include hS hc hcC

/-- The scaled bias and the error in the scaled actual covariance tend to zero
uniformly in the deterministic times and entries of the given list. -/
theorem recordAt_bias_covariance (hH : 0 ≤ H)
    (f : Fin a → Point d → ℝ) (hf : ∀ i, Measurable (f i))
    (bf : ∀ i, ∃ B : ℝ, ∀ x, |f i x| ≤ B) :
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ t : ClockInterval H, ∀ i,
      Real.sqrt (population n) *
        |(∫ ω, S.recordAt n ω t (f i) ∂runLaw M.toSamplerData n) -
          fluidRecordMean M t (f i)| < ε) ∧
    (∀ ε : ℝ, 0 < ε → ∀ᶠ n in atTop, ∀ s t : ClockInterval H, ∀ i j,
      |population n * covariance (fun ω => S.recordAt n ω s (f i))
        (fun ω => S.recordAt n ω t (f j)) (runLaw M.toSamplerData n) -
        oracleXiCov M c C κ s (f i) t (f j)| < ε) := by
  obtain ⟨_,_,both⟩ := commonGaussianRecordPathLaw_with_moments M hc hcC κ hH f hf bf
  have h := (both S hS).2
  constructor
  · intro ε hε
    filter_upwards [h.uniformMean ε hε] with n hn t i
    have hx := (S.recordAt_memLp_two n t.2.1 (hf i) (bf i)).integrable (by norm_num)
    simpa only [centeredRecord, integral_const_mul, integral_sub hx (integrable_const _),
      integral_const, probReal_univ, one_smul, abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)] using hn t i
  · intro ε hε
    filter_upwards [h.uniformCov ε hε] with n hn s t i j
    have hs := S.recordAt_memLp_two n s.2.1 (hf i) (bf i)
    have ht := S.recordAt_memLp_two n t.2.1 (hf j) (bf j)
    have hN : 0 ≤ population n := by unfold population; positivity
    have hcov := hn s t i j
    dsimp only [covEntry] at hcov
    have he := covariance_eq_sub (S.centeredRecord_memLp n s.2.1 (hf i) (bf i))
      (S.centeredRecord_memLp n t.2.1 (hf j) (bf j))
    simp only [Pi.mul_apply] at he
    rw [← he] at hcov
    simpa only [centeredRecord, covariance_const_mul_left, covariance_const_mul_right,
      covariance_sub_const_left (hs.integrable (by norm_num)),
      covariance_sub_const_right (ht.integrable (by norm_num)), ← mul_assoc, Real.mul_self_sqrt hN]
      using hcov

/-- The strict record at one deterministic terminal cut has the variance
computed by the supported backward response, with initialization included. -/
theorem strictUnitRecord_variance (hb : 0 ≤ b) :
    let f := cutTest M (r b) (fun _ => 1)
    Tendsto (fun n => population n * variance (fun ω => S.recordAt n ω b f)
      (runLaw M.toSamplerData n)) atTop
      (𝓝 (scaleClockVariance (fun u => gaussianSchedule M (oracleFit M c C κ u)) b)) := by
  intro f
  obtain ⟨hm,hf⟩ := movingCut_test_bound M measurable_const
    (fun _ : Point d => show |(1:ℝ)| ≤ 1 by norm_num) (r b)
  have h := (S.recordAt_bias_covariance κ hc hcC hS hb (fun _ : Fin 1 => f)
    (fun _ => hm) (fun _ => ⟨1,hf⟩)).2
  apply Metric.tendsto_nhds.mpr
  intro ε hε
  filter_upwards [h ε hε] with n hn
  have hv : AEMeasurable (fun ω => S.recordAt n ω b f) (runLaw M.toSamplerData n) :=
    (S.recordAt_memLp_two n hb hm ⟨1,hf⟩).aestronglyMeasurable.aemeasurable
  rw [Real.dist_eq,← covariance_self hv,← oracleXiCov_strict_unit M c C κ hb]
  exact hn ⟨b,hb,le_rfl⟩ ⟨b,hb,le_rfl⟩ 0 0

end ParticleReview.AdaptiveRule
