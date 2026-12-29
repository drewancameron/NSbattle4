module

public import ParticleLateStopClock
public import ParticleLateStopGap
import InitialObservationCLT

/-! # Uncorrected stopping-time fluctuations from a small-cut rate

The Gaussian walk uses the same fixed proposal and population as the original
model. Center at the exact deterministic crossing of each tolerance. The
pivot uses the observed completed evidence and the G3 fit on that prefix.
-/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology NestedSampling
namespace ParticleReview.Shrinking
variable {d : ℕ} (M : Model d) {δ t : ℕ → ℝ}

theorem shrinking_fluid_clt_of_rate {γ : ℝ} (hg : 0 ≤ γ) (hγ : γ < 1)
    (hs : SmallCutRate M γ) (hdim : 1 - γ ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let Y := fluidRemainder M δ t
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Y n ω - M.evidence|}) atTop (𝓝 0) := by
  intro Y
  let X := normalizedRemainder M δ
  have h := normalizedRemainder_approx M hδ hd
  have he := shrinking_fluid_gap_of_rate M hg hγ hs hdim hδ hd ht
  constructor
  · apply tendstoInDistribution_of_row_perturbation h.evidence.1
      (fun n => ((measurable_fluidRemainder M δ t n).sub_const _).const_mul _)
      (fun n => ((h.1 n).sub_const _).const_mul _)
    intro ε hε
    simpa only [Real.norm_eq_abs, ← mul_sub,sub_sub_sub_cancel_right,abs_mul,
      abs_of_nonneg (Real.sqrt_nonneg _),abs_sub_comm (fluidRemainder M δ t _ _)] using he ε hε
  · intro ε hε
    have hu := (he _ (half_pos hε)).add (h.evidence_lln _ (half_pos hε))
    rw [zero_add] at hu
    apply tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds hu (fun _ => bot_le)
    intro n
    refine le_trans (measure_mono ?_) (measure_union_le _ _)
    intro ω hω
    change ε ≤ |Y n ω - M.evidence| at hω
    change ε/2 ≤ Real.sqrt (population n) * |X n ω - Y n ω| ∨ ε/2 ≤ |X n ω - M.evidence|
    have hp : 1 ≤ Real.sqrt (population n) :=
      Real.one_le_sqrt.mpr (by unfold population; linarith [Nat.cast_nonneg (α := ℝ) n])
    have hb := abs_sub_le (Y n ω) (X n ω) M.evidence
    rw [abs_sub_comm (Y n ω) (X n ω)] at hb
    by_contra! hbad
    linarith only [hω,hb,hbad.1,hbad.2,le_mul_of_one_le_left (abs_nonneg (X n ω - Y n ω)) hp]

/-- The signed fluctuation is deterministic crossing minus physical time.
There is no upper or lower rate condition on the vanishing tolerances. -/
theorem shrinking_time_of_rate {γ : ℝ} (hg : 0 ≤ γ) (hγ : γ < 1)
    (hs : SmallCutRate M γ) (hdim : 1 - γ ≤ peakExponent M)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence * D n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  intro D K
  obtain ⟨ha,hb⟩ := shrinking_fluid_clt_of_rate M hg hγ hs hdim hδ hd ht
  have hclt := stop_log_clt M (measurable_fluidRemainder M δ t) hb ha
  have he (n) (ω : Noise M.toSamplerData n) :
      Real.log (fluidRemainder M δ t n ω) - Real.log M.evidence = D n ω := by
    have hm : 0 < fluidLiveMean M (t n) M.likelihood :=
      div_pos (remainderCentre_pos M (ht n).1.le) (Real.exp_pos _)
    rw [fluidRemainder,log_weight_time M hδ ht n ω hm,div_self hm.ne',Real.log_one,add_zero]
  simp_rw [he] at hclt
  refine ⟨hclt,?_⟩
  let V := fun n ω => g3EvidenceVariance M n (K n ω) ω
  have hk (n) : Measurable (K n) := measurable_stopIndex ..
  have hmV (n) : Measurable (V n) :=
    measurable_g3TotalCov_at_index (.gaussian M) (EvidenceBounds.likelihood M).meas
      (EvidenceBounds.likelihood M).meas n (hk n)
  have hp := studentized_gaussian_rows (lateVariance_pos M) hclt hmV
    (g3EvidenceVariance_late M (gaussian_late_stop M hδ hd))
  have hz : 0 < M.evidence := (remainderCentre_zero M) ▸ remainderCentre_pos M le_rfl
  have hs := continuous_comp_slutsky_rows (g := fun p : ℝ × ℝ => p.1 * (p.2 / M.evidence))
    (by fun_prop) hp (measurable_evidenceAt hk) (evidenceAt_lln K)
  apply hs.congr
  · intro n
    apply ae_of_all
    intro ω
    have hy : stoppedTotal M (hδ n) n ω = evidenceAt M K n ω :=
      Option.some.inj ((reportedEvidence_of_pos M (hδ n) n ω).symm.trans
        (reportedEvidence_of_hit _ _ _ _ (stopExists_of_pos M n ω (hδ n))))
    dsimp only
    rw [hy,g3EvidenceSE,div_div_eq_mul_div]
    change Real.sqrt (population n) * M.evidence * D n ω / Real.sqrt (V n ω) *
      (evidenceAt M K n ω / M.evidence) = _ / Real.sqrt (V n ω)
    field_simp [hz.ne']
  · apply ae_of_all
    intro ω
    simp [hz.ne']

theorem shrinking_fluid_clt (hdim : (d : ℝ) ≤ 2 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let Y := fluidRemainder M δ t
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (Y n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    ∀ ε : ℝ, 0 < ε → Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |Y n ω - M.evidence|}) atTop (𝓝 0) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1 - 0 ≤ peakExponent M := by rw [sub_zero]; exact (one_le_div hd').mpr hdim
  exact shrinking_fluid_clt_of_rate M le_rfl zero_lt_one (smallCutRate_zero M) hp hδ hd ht

/-- The signed fluctuation is deterministic crossing minus physical time.
There is no upper or lower rate condition on the vanishing tolerances. -/
theorem shrinking_time_all (hdim : (d : ℝ) ≤ 2 * M.b)
    (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0))
    (ht : ∀ n, 0 < t n ∧ remainderCentre M (t n) = δ n * deadCentre M (t n)) :
    let D := fun n ω => t n - firstHitTime M (δ n) n ω
    let K := fun n ω => stopIndex M.toSamplerData n ω (δ n)
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * M.evidence * D n ω)
      atTop id (runLaw M.toSamplerData) (gaussianReal 0 (lateVariance M).toNNReal) ∧
    TendstoInDistribution (fun n ω => stoppedTotal M (hδ n) n ω * D n ω /
      g3EvidenceSE M n (K n ω) ω) atTop id (runLaw M.toSamplerData) (gaussianReal 0 1) := by
  have hd' : 0 < (d:ℝ) := Nat.cast_pos.mpr (lt_of_lt_of_le (by decide : 0 < 2) M.dim)
  have hp : 1 - 0 ≤ peakExponent M := by rw [sub_zero]; exact (one_le_div hd').mpr hdim
  exact shrinking_time_of_rate M le_rfl zero_lt_one (smallCutRate_zero M) hp hδ hd ht

end ParticleReview.Shrinking
