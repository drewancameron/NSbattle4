module

public import ParticleMeshJointTotal
public import ParticleBandProportional
public import ParticleLateStopRemainder
public import ParticleLateInferenceFit
import all InitialBirthCLT
import Mathlib.MeasureTheory.Measure.LevyConvergence

/-! # Joint Gaussian projection with evidence on the same prefix

At a fixed integer horizon the terminal phase of the rare statistic
is paired with the full completed evidence. The comparison to the
strict-hit remainder is made only after this factorization.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Real NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d)

/-- The factorization is tested at every frequency, including zero. -/
theorem band_phase_limit (J : ℕ) {X : ∀ n, Noise M.toSamplerData n → ℝ}
    (hm : ∀ n, Measurable (X n)) {v : ℝ} (hv : 0 ≤ v)
    (h : ∀ s : ℝ, ∃ T : PhaseTest M.toSamplerData J,
      (∀ n ω, T.value n (completed n J) ω = Complex.exp ((s * X n ω : ℝ) * Complex.I)) ∧
      Tendsto T.centre atTop (𝓝 (exp (-(s^2/2)*v) : ℂ))) (b : ℝ) :
    let V := v + b^2 * scheduledTotalVariance (.gaussian M) J M.likelihood
    0 ≤ V ∧ TendstoInDistribution (fun n ω => X n ω + b *
      (sqrt (population n) * (totalAt (.gaussian M) J M.likelihood n ω - M.evidence)))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 V.toNNReal) := by
  intro V
  let μ := runLaw M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let Y n ω := sqrt (population n) * (totalAt S J M.likelihood n ω - M.evidence)
  have hY n : Measurable (Y n) := ((measurable_totalAt S J
    M.toSamplerData.likelihood_measurable n).sub_const _).const_mul _
  have hZ n := (hm n).add ((hY n).const_mul b)
  obtain ⟨hW,hl,_⟩ := fixedTotal_law (f := M.likelihood) S (RefreshSchedule.gaussian_reversible M)
    M.toSamplerData.likelihood_measurable (PositivePayoff.likelihood M).bounded J
  have hV : 0 ≤ V := add_nonneg hv (mul_nonneg (sq_nonneg _) hW)
  refine ⟨hV,TendstoInDistribution.of_tendsto_charFun (fun n => (hZ n).aemeasurable)
    aemeasurable_id ?_⟩
  intro s
  obtain ⟨T,hT,hc⟩ := h s
  have hy := hl.tendsto_charFun (s*b)
  rw [Measure.map_id,charFun_centered _ hW] at hy
  have hy' := hy.congr (fun n => charFun_row ((hY n).aemeasurable (μ := μ n)) (s*b))
  have hlim := (T.evidence (Nat.cast_nonneg J) (s*b)).add (hc.mul hy')
  rw [zero_add,← Complex.ofReal_mul,← exp_add,
    show -(s^2/2)*v + -((s*b)^2/2)*scheduledTotalVariance S J M.likelihood =
      -(s^2/2)*V by unfold V S; ring] at hlim
  rw [Measure.map_id,charFun_centered _ hV]
  refine hlim.congr fun n => ?_
  erw [sub_add_cancel,charFun_row (hZ n).aemeasurable]
  apply integral_congr_ae
  refine ae_of_all _ fun ω => ?_
  change T.value n (completed n J) ω * Complex.exp ((s*b * Y n ω : ℝ) * Complex.I) =
    Complex.exp ((s * (X n ω + b * Y n ω) : ℝ) * Complex.I)
  rw [hT,← Complex.exp_add,mul_add s,← mul_assoc s b,Complex.ofReal_add,add_mul]

theorem band_evidence_near {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) :
    BandNear M (fun _ n ω => sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence))
      (fun J n ω => sqrt (population n) *
        (totalAt (.gaussian M) J M.likelihood n ω - M.evidence)) := by
  intro ε he
  have h := normalizedRemainder_approx M hδ hd
  filter_upwards [h.2.2 _ (mul_pos he he)] with J hJ
  filter_upwards [hJ] with n hn
  let Z := totalAt (.gaussian M) J M.likelihood n
  have hz : MemLp Z 2 (runLaw M.toSamplerData n) :=
    .of_bound (measurable_totalAt _ _ M.toSamplerData.likelihood_measurable n).aestronglyMeasurable
      1 (ae_of_all _ fun ω => abs_gridTotal _ (PositivePayoff.likelihood M).bounded n ω _)
  have hu := ((h.2.1 n).sub hz).const_mul (sqrt (population n))
  have hi := mul_meas_ge_le_integral_of_nonneg (ae_of_all _ fun _ => norm_nonneg _)
    (hu.integrable (by norm_num)).norm ε
  simp only [← mul_sub,sub_sub_sub_cancel_right]
  exact (mul_le_mul_iff_right₀ he).mp (hi.trans ((late_integral_norm_le hu).trans hn))

end ParticleReview.Shrinking
