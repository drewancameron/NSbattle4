module

public import EvidenceCentre
public import StoppingMeasurability

/-! # Consistency of the uncapped first strict hit -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Set
open scoped Topology

namespace NestedSampling
variable {d m l : ℕ}

/-- The signed gap tested after completing event k, including its replacement. -/
def stoppingGap (M : Model d) (n : ℕ) (ω : Noise M.toSamplerData n) (δ : ℝ) (k : ℕ) : ℝ :=
  liveRemainder M.toSamplerData n ω k - δ * deadSum M.toSamplerData n ω k

def stoppingGapCentre (M : Model d) (δ t : ℝ) : ℝ :=
  remainderCentre M t - δ * deadCentre M t

/-- The particle-law input for first-hit consistency. It controls only the event grid
through H, and concerns the signed gap that the algorithm actually tests. -/
def StoppingGapConsistent (M : Model d) (δ H : ℝ) : Prop :=
  ∀ η : ℝ, 0 < η → Tendsto (fun n => runLaw M.toSamplerData n
    {ω | ∃ k : ℕ, (k : ℝ) / population n ≤ H ∧
      η ≤ |stoppingGap M n ω δ k - stoppingGapCentre M δ (k / population n)|}) atTop (𝓝 0)

theorem measurableSet_stoppingGap_error (M : Model d) (δ H η : ℝ) (n : ℕ) :
    MeasurableSet {ω | ∃ k : ℕ, (k : ℝ) / population n ≤ H ∧
      η ≤ |stoppingGap M n ω δ k - stoppingGapCentre M δ (k / population n)|} := by
  rw [Set.ofPred_exists]
  refine MeasurableSet.iUnion fun k => (MeasurableSet.const _).inter ?_
  have hg := (measurable_liveRemainder M.toSamplerData n k).sub
    ((measurable_deadSum M.toSamplerData n k).const_mul δ)
  exact measurableSet_le measurable_const (continuous_abs.measurable.comp (hg.sub_const _))

private theorem strictAntiOn_stoppingGapCentre (M : Model d) {δ : ℝ} (hδ : 0 < δ) :
    StrictAntiOn (stoppingGapCentre M δ) (Ici 0) := by
  intro s hs t ht hst
  have hlt := strictAntiOn_remainderCentre M hs ht hst
  have hdead : deadCentre M s < deadCentre M t := by
    linarith [deadCentre_add_remainderCentre M s, deadCentre_add_remainderCentre M t]
  exact sub_lt_sub hlt (mul_lt_mul_of_pos_left hdead hδ)

/-- On a sufficiently fine row, the event completed at b occurs after c and by b. -/
private theorem eventually_completed_between {c b : ℝ} (hc : 0 < c) (hcb : c < b) :
    ∀ᶠ n : ℕ in atTop, c < (completed n b : ℝ) / population n ∧
      (completed n b : ℝ) / population n ≤ b := by
  obtain ⟨n₀, hn₀⟩ := exists_nat_gt (1 / (b - c))
  filter_upwards [eventually_ge_atTop n₀] with n hn
  have hN : 0 < population n := by unfold population; positivity
  have hmesh : 1 < population n * (b-c) := (div_lt_iff₀ (sub_pos.mpr hcb)).mp (by
    unfold population
    linarith [show (n₀ : ℝ) ≤ n by exact_mod_cast hn])
  constructor
  · apply (lt_div_iff₀ hN).mpr
    dsimp [completed]
    nlinarith [Nat.lt_floor_add_one (population n * b)]
  · apply (div_le_iff₀ hN).mpr
    simpa [completed, mul_comm] using Nat.floor_le (mul_nonneg hN.le (hc.trans hcb).le)

/-- Uniform consistency of the gap through a horizon strictly after the crossing gives
row-law convergence of the uncapped first-hit time divided by the population. -/
theorem tendsto_stopIndex_of_gapConsistent (M : Model d) {δ H t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (htH : t < H) (hcross : remainderCentre M t = δ * deadCentre M t)
    (hgap : StoppingGapConsistent M δ H) (ε : ℝ) (hε : 0 < ε) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | ε ≤ |(stopIndex M.toSamplerData n ω δ : ℝ) / population n - t|}) atTop (𝓝 0) := by
  obtain ⟨a, ha, hat⟩ := exists_between (max_lt ht (sub_lt_self t hε))
  obtain ⟨b, htb, hb⟩ := exists_between (lt_min htH (lt_add_of_pos_right t hε))
  obtain ⟨c, htc, hcb⟩ := exists_between htb
  have ha' : 0 < a := (le_max_left _ _).trans_lt ha
  have haε : t - ε < a := (le_max_right _ _).trans_lt ha
  have hmono := strictAntiOn_stoppingGapCentre M hδ
  have hzero : stoppingGapCentre M δ t = 0 := sub_eq_zero.mpr hcross
  have hleft : 0 < stoppingGapCentre M δ a := hzero ▸ hmono ha'.le ht.le hat
  have hright : stoppingGapCentre M δ c < 0 := hzero ▸ hmono ht.le (ht.trans htc).le htc
  let η := min (stoppingGapCentre M δ a) (-stoppingGapCentre M δ c)
  have hη : 0 < η := lt_min hleft (neg_pos.mpr hright)
  apply tendsto_of_tendsto_of_tendsto_of_le_of_le' tendsto_const_nhds (hgap η hη)
    (Eventually.of_forall fun _ => bot_le)
  filter_upwards [eventually_completed_between (ht.trans htc) hcb] with n hn
  apply measure_mono
  intro ω hbad
  by_contra hgood
  have good (k : ℕ) (hk : (k : ℝ) / population n ≤ H) :
      |stoppingGap M n ω δ k - stoppingGapCentre M δ (k / population n)| < η :=
    lt_of_not_ge fun he => hgood ⟨k, hk, he⟩
  let j := completed n b
  let k := stopIndex M.toSamplerData n ω δ
  have hN : 0 < population n := by unfold population; positivity
  have hj : 0 < (j : ℝ) / population n := (ht.trans htc).trans hn.1
  have hj1 : 1 ≤ j := by
    by_contra! he
    have : j = 0 := by omega
    simp [this] at hj
  have hbH : b ≤ H := hb.le.trans (min_le_left _ _)
  have he := (abs_lt.mp (good j (hn.2.trans hbH))).2
  have hG := hmono.antitoneOn (ht.trans htc).le hj.le hn.1.le
  have hjhit : stoppingGap M n ω δ j < 0 := by
    have : η ≤ -stoppingGapCentre M δ c := min_le_right _ _
    linarith
  have hkj : k ≤ j := stopIndex_le_of_hit M.toSamplerData n ω δ hj1 (sub_neg.mp hjhit)
  have hkt : (k : ℝ) / population n ≤ b :=
    (div_le_div_of_nonneg_right (by exact_mod_cast hkj) hN.le).trans hn.2
  have hk0 : 0 ≤ (k : ℝ) / population n := div_nonneg (Nat.cast_nonneg _) hN.le
  have hka : a < (k : ℝ) / population n := by
    by_contra! hle
    have hg := hmono.antitoneOn hk0 ha'.le hle
    have hl := (abs_lt.mp (good k (hkt.trans hbH))).1
    have hhit : stoppingGap M n ω δ k < 0 :=
      sub_neg.mpr (stopIndex_spec M.toSamplerData n ω δ (stopExists_of_pos M n ω hδ)).2
    have : η ≤ stoppingGapCentre M δ a := min_le_left _ _
    linarith
  have hbε := hb.trans_le (min_le_right _ _)
  change ε ≤ |(k : ℝ) / population n - t| at hbad
  exact hbad.not_gt (abs_lt.mpr ⟨by linarith, by linarith⟩)

/-- The probability that the first strict hit lies beyond the last observed event vanishes. -/
theorem tendsto_lateHit_of_gapConsistent (M : Model d) {δ H t : ℝ} (hδ : 0 < δ)
    (ht : 0 < t) (htH : t < H) (hcross : remainderCentre M t = δ * deadCentre M t)
    (hgap : StoppingGapConsistent M δ H) :
    Tendsto (fun n => runLaw M.toSamplerData n
      {ω | completed n H < stopIndex M.toSamplerData n ω δ}) atTop (𝓝 0) := by
  refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
    (tendsto_stopIndex_of_gapConsistent M hδ ht htH hcross hgap (H-t) (sub_pos.mpr htH))
    (fun _ => bot_le) (fun n => measure_mono ?_)
  intro ω (hω : completed n H < stopIndex M.toSamplerData n ω δ)
  have hN : 0 < population n := by unfold population; positivity
  have hlate : H < (stopIndex M.toSamplerData n ω δ : ℝ) / population n := by
    apply (lt_div_iff₀ hN).mpr
    simpa [mul_comm] using Nat.lt_of_floor_lt hω
  exact (sub_le_sub_right hlate.le t).trans (le_abs_self _)

/-- Transferring a real-valued weak limit across events whose row probabilities vanish.
This formulation allows the sample space and its probability law to vary with the row. -/
private theorem tendstoInDistribution_of_agree_off {Ω : ℕ → Type*} [∀ n, MeasurableSpace (Ω n)]
    (μ : (n : ℕ) → Measure (Ω n)) [∀ n, IsProbabilityMeasure (μ n)]
    (ν : Measure ℝ) [IsProbabilityMeasure ν] (X Y : (n : ℕ) → Ω n → ℝ)
    (A : (n : ℕ) → Set (Ω n)) (hA : Tendsto (fun n => μ n (A n)) atTop (𝓝 0))
    (hagree : ∀ n ω, ω ∉ A n → Y n ω = X n ω)
    (hY : ∀ n, AEMeasurable (Y n) (μ n)) (hX : TendstoInDistribution X atTop id μ ν) :
    TendstoInDistribution Y atTop id μ ν := by
  refine (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ hY
    (aemeasurable_id (μ := ν))).mpr fun f => ?_
  have hlim := (tendstoInDistribution_iff_forall_integral_rclike_tendsto ℝ
    hX.forall_aemeasurable hX.aemeasurable_limit).mp hX f
  have hint {n : ℕ} {Z : Ω n → ℝ} (hZ : AEMeasurable Z (μ n)) :
      Integrable (fun ω => f (Z ω)) (μ n) :=
    Integrable.of_bound (f.continuous.measurable.comp_aemeasurable hZ).aestronglyMeasurable
      ‖f‖ (ae_of_all _ fun ω => f.norm_coe_le_norm _)
  have hdiff : Tendsto (fun n => (∫ ω, f (Y n ω) ∂μ n) - ∫ ω, f (X n ω) ∂μ n) atTop (𝓝 0) := by
    apply tendsto_zero_iff_norm_tendsto_zero.mpr
    have hreal : Tendsto (fun n => (μ n).real (A n)) atTop (𝓝 0) := by
      simpa only [measureReal_def, ENNReal.toReal_zero, Function.comp_def] using
        (ENNReal.continuousAt_toReal ENNReal.zero_ne_top).tendsto.comp hA
    refine tendsto_of_tendsto_of_tendsto_of_le_of_le tendsto_const_nhds
      (by simpa using hreal.const_mul (2 * ‖f‖)) (fun _ => norm_nonneg _) (fun n => ?_)
    rw [← integral_sub (hint (hY n)) (hint (hX.forall_aemeasurable n)),
      ← setIntegral_eq_integral_of_forall_compl_eq_zero (s := A n)
        (f := fun ω => f (Y n ω) - f (X n ω)) (fun ω hω => sub_eq_zero.mpr (congrArg f (hagree n ω hω)))]
    exact norm_setIntegral_le_of_norm_le_const (measure_lt_top _ _) fun ω _ =>
      (norm_sub_le _ _).trans (by linarith [f.norm_coe_le_norm (Y n ω), f.norm_coe_le_norm (X n ω)])
  simpa only [sub_add_cancel, zero_add] using hdiff.add hlim

/-- The error observed at the earlier of the first strict hit and the final horizon event. -/
def cappedStoppedError (M : Model d) (δ H : ℝ) (n : ℕ) (ω : Noise M.toSamplerData n) : ℝ :=
  Real.sqrt (population n) * (total M.toSamplerData n ω
    (min (stopIndex M.toSamplerData n ω δ) (completed n H)) - M.evidence)

/-- Capping the event index agrees exactly with evaluating the evidence fluctuation
path at the rescaled stopping time capped by the observation horizon. -/
theorem cappedStoppedError_eq_fluctuation (M : Model d) (F : Tests M m l) (δ H : ℝ)
    (n : ℕ) (ω : Noise M.toSamplerData n) :
    cappedStoppedError M δ H n ω = fluctuation M F n ω
      (min ((stopIndex M.toSamplerData n ω δ : ℝ) / population n) H) .evidence := by
  have hN : 0 < population n := by unfold population; positivity
  have hmono : Monotone (completed n) := fun _ _ h => Nat.floor_mono (mul_le_mul_of_nonneg_left h hN.le)
  have hgrid (k : ℕ) : completed n ((k : ℝ) / population n) = k := by
    unfold completed
    rw [show population n * ((k : ℝ) / population n) = k by field_simp, Nat.floor_natCast]
  simp only [cappedStoppedError, fluctuation, observation, centre, hmono.map_min, hgrid]

private theorem uncapped_stopped_limit (M : Model d) {δ H : ℝ} (hδ : 0 < δ)
    (ν : Measure ℝ) [IsProbabilityMeasure ν]
    (hlate : Tendsto (fun n => runLaw M.toSamplerData n
      {ω | completed n H < stopIndex M.toSamplerData n ω δ}) atTop (𝓝 0))
    (hcap : TendstoInDistribution (cappedStoppedError M δ H) atTop id (runLaw M.toSamplerData) ν) :
    TendstoInDistribution (fun n ω => Real.sqrt (population n) * (stoppedTotal M hδ n ω - M.evidence))
      atTop id (runLaw M.toSamplerData) ν := by
  apply tendstoInDistribution_of_agree_off _ ν _ _
    (fun n => {ω | completed n H < stopIndex M.toSamplerData n ω δ}) hlate _ _ hcap
  · intro n ω hω
    have hk : stopIndex M.toSamplerData n ω δ ≤ completed n H := le_of_not_gt hω
    rw [cappedStoppedError, min_eq_left hk]
    simp only [stoppedTotal, stopIndex, stopTime,
      dite_eq_left (stopExists_of_pos M n ω hδ), Option.getD_some]
  · exact fun n => (((measurable_stoppedTotal M hδ n).sub_const _).const_mul _).aemeasurable

/-- Assemble the stopping statement from the gap law and the remaining Gaussian
convergence of the evidence error evaluated at the capped random event. -/
theorem stoppedEvidenceCLT_of_gapConsistent (M : Model d) (F : Tests M m l) (H : ℝ)
    (hgap : ∀ δ, 0 < δ → StoppingGapConsistent M δ H)
    (houtput : ∀ (δ : ℝ), 0 < δ → ∀ t : ℝ, 0 < t →
      remainderCentre M t = δ * deadCentre M t → t < H →
      TendstoInDistribution (cappedStoppedError M δ H)
        atTop id (runLaw M.toSamplerData) (gaussianReal 0 (limitCov M F t .evidence t .evidence).toNNReal)) :
    StoppedEvidenceCLT M F H := by
  intro δ hδ
  obtain ⟨t, ht, heq, huniq⟩ := exists_unique_evidenceCrossing M hδ
  refine ⟨t, ht, heq, huniq, fun n => (measurable_stopIndex _ n δ).aemeasurable,
    fun n ω => stopExists_of_pos M n ω hδ, fun htH => ?_⟩
  exact ⟨tendsto_stopIndex_of_gapConsistent M hδ ht htH heq (hgap δ hδ),
    uncapped_stopped_limit M hδ _ (tendsto_lateHit_of_gapConsistent M hδ ht htH heq (hgap δ hδ))
      (houtput δ hδ t ht heq htH)⟩

/-- At horizon zero every positive deterministic crossing lies beyond the observation window. -/
theorem stoppedEvidenceCLT_zero (M : Model d) (F : Tests M m l) : StoppedEvidenceCLT M F 0 := by
  intro δ hδ
  obtain ⟨t, ht, heq, huniq⟩ := exists_unique_evidenceCrossing M hδ
  exact ⟨t, ht, heq, huniq, fun n => (measurable_stopIndex _ n δ).aemeasurable,
    fun n ω => stopExists_of_pos M n ω hδ, fun hneg => (ht.asymm hneg).elim⟩

end NestedSampling
