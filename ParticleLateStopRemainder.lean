module

public import ParticleLateStopBracket
public import ParticleLateLaw

/-! # The normalized remainder at every shrinking likelihood stop

Use the live mean after the stopping replacement and the assigned
geometric weight. The one-event relative bracket transfers the full
root-population approximation, including the actual variance.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ : ℕ → ℝ}

/-- The live remainder divided by the target fraction δ/(1+δ). -/
def normalizedRemainder (δ : ℕ → ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  (1+δ n) * liveRemainder M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n)) / δ n

theorem measurable_normalizedRemainder (δ : ℕ → ℝ) (n : ℕ) :
    Measurable (normalizedRemainder M δ n) := by
  have h := (measurable_from_prod_countable_left
    (f := fun z : Noise M.toSamplerData n × ℕ => liveRemainder M.toSamplerData n z.1 z.2)
    (measurable_liveRemainder M.toSamplerData n)).comp
      (measurable_id.prodMk (measurable_stopIndex M.toSamplerData n (δ n)))
  exact (h.const_mul _).div_const _

theorem normalizedRemainder_gap (hδ : ∀ n, 0 < δ n) (n : ℕ) (ω : Noise M.toSamplerData n) :
    |normalizedRemainder M δ n ω -
      total M.toSamplerData n ω (stopIndex M.toSamplerData n ω (δ n))| ≤ 1 / population n := by
  simpa only [normalizedRemainder, RefreshSchedule.gaussian_liveRemainder,
    RefreshSchedule.gaussian_stopIndex, RefreshSchedule.gaussian_total] using
    stop_absolute_bracket (.gaussian M) (hδ n) n ω

theorem normalizedRemainder_approx (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    LateApprox (.gaussian M) M.likelihood (normalizedRemainder M δ) := by
  let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
  let Y := evidenceAt M K
  let X := normalizedRemainder M δ
  have hY : LateApprox (.gaussian M) M.likelihood Y :=
    gaussian_late_evidence M (fun _ => measurable_stopIndex ..) (gaussian_late_stop M hδ hd)
  have hm := measurable_normalizedRemainder M δ
  refine ⟨hm,fun n => ?_,?_⟩
  · have hb : MemLp (X n - Y n) 2 (runLaw M.toSamplerData n) :=
      MemLp.of_bound ((hm n).sub (hY.1 n)).aestronglyMeasurable (1 / population n)
        (ae_of_all _ (normalizedRemainder_gap M hδ n))
    simpa only [sub_add_cancel] using hb.add (hY.2.1 n)
  intro ε hε
  have hN : Tendsto population atTop atTop :=
    tendsto_atTop_add_const_right atTop (2:ℝ) tendsto_natCast_atTop_atTop
  have hr := (Real.tendsto_sqrt_atTop.comp hN).const_div_atTop 1
  filter_upwards [hY.2.2 _ (half_pos hε)] with l hl
  filter_upwards [hl, hr.eventually_lt_const (half_pos hε)] with n hn hsmall
  let T := totalAt (.gaussian M) l M.likelihood n
  have ht : MemLp T 2 (runLaw M.toSamplerData n) :=
    MemLp.of_bound (measurable_totalAt _ _ M.toSamplerData.likelihood_measurable n).aestronglyMeasurable
      1 (ae_of_all _ fun ω => abs_gridTotal _ (PositivePayoff.likelihood M).bounded n ω _)
  have hy := L2Cap.of_norm (((hY.2.1 n).sub ht).const_mul (Real.sqrt (population n))) hn
  apply (((L2Cap.const _ (half_pos hε).le).add hy).weaken (add_halves ε).le).lp
  intro ω
  have hp : 0 < population n := by unfold population; positivity
  have he : Real.sqrt (population n) * (1 / population n) = 1 / Real.sqrt (population n) := by
    field_simp
    rw [Real.sq_sqrt hp.le]
  change |Real.sqrt (population n) * (X n ω - T ω)| ≤
    ε/2 + |Real.sqrt (population n) * (Y n ω - T ω)|
  rw [show X n ω - T ω = X n ω - Y n ω + (Y n ω - T ω) by ring, mul_add]
  apply (abs_add_le ..).trans (add_le_add _ le_rfl)
  rw [abs_mul, abs_of_nonneg (Real.sqrt_nonneg _)]
  exact (mul_le_mul_of_nonneg_left (normalizedRemainder_gap M hδ n ω)
    (Real.sqrt_nonneg _)).trans (he.le.trans hsmall.le)

/-- The limiting variance and its estimate include the random stopping decision. -/
theorem shrinking_remainder_all (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) :
    let X := normalizedRemainder M δ
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    let w := fun n => variance (X n) (runLaw M.toSamplerData n)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (X n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    Tendsto (fun n => Real.sqrt (population n) *
      ((∫ ω, X n ω ∂runLaw M.toSamplerData n) - M.evidence)) atTop (𝓝 0) ∧
    Tendsto (fun n => population n * w n) atTop (𝓝 (lateVariance M)) ∧
    (∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n {ω |
      ε ≤ |(g3EvidenceVariance M n (K n ω) ω / population n) / w n - 1|}) atTop (𝓝 0)) ∧
    TendstoInDistribution (fun n ω => (X n ω - M.evidence) / g3EvidenceSE M n (K n ω) ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro X K w
  have h := normalizedRemainder_approx M hδ hd
  have hl := gaussian_late_stop M hδ hd
  exact ⟨h.evidence.1, h.evidence.2.1, h.evidence.2.2, h.evidence_ratio hl,
    h.evidence_pivot (fun _ => measurable_stopIndex ..) hl⟩

end ParticleReview.Shrinking
