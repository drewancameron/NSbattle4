module

public import ParticleLateStopRemainder
public import ParticleLateCutoffNoise

/-! # A fixed prefix approximates corrected evidence events

The normalized remainder at every shrinking strict stop has a centered
Gaussian limit with positive variance. Its half-line events are therefore
approximated in probability by the same half-line for the completed total
at a fixed integer time. That event is measurable with respect to the
deletion history at the corresponding event index. -/

@[expose] public section
noncomputable section
open MeasureTheory ProbabilityTheory Filter Topology Set NestedSampling
open scoped NNReal symmDiff
namespace ParticleReview.Shrinking

/-- The centered Gaussian density is bounded by its value at the origin. -/
private theorem gaussian_window {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    (gaussianReal 0 v).real (Ico a c) ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ * (c - a) := by
  have hf (x : ℝ) : ‖gaussianPDFReal 0 v x‖ ≤ (Real.sqrt (2 * Real.pi * v))⁻¹ := by
    rw [Real.norm_eq_abs, abs_of_nonneg (gaussianPDFReal_nonneg _ _ _), gaussianPDFReal]
    refine mul_le_of_le_one_right (inv_nonneg.mpr (Real.sqrt_nonneg _))
      (Real.exp_le_one_iff.mpr ?_)
    exact div_nonpos_of_nonpos_of_nonneg (neg_nonpos.mpr (sq_nonneg _)) (by positivity)
  rw [measureReal_def, gaussianReal_apply_eq_integral _ hv,
    ENNReal.toReal_ofReal (integral_nonneg fun _ => gaussianPDFReal_nonneg _ _ _)]
  have h := norm_setIntegral_le_of_norm_le_const (μ := volume) (s := Ico a c)
    measure_Ico_lt_top (fun x _ => hf x)
  rw [Real.volume_real_Ico_of_le hac] at h
  exact (Real.le_norm_self _).trans h

/-- Increments of the centered Gaussian distribution function. -/
private theorem gaussian_increment {v : ℝ≥0} (hv : v ≠ 0) {a c : ℝ} (hac : a ≤ c) :
    (gaussianReal 0 v).real (Iio c) - (gaussianReal 0 v).real (Iio a) ≤
      (Real.sqrt (2 * Real.pi * v))⁻¹ * (c - a) := by
  have hd : Disjoint (Iio a) (Ico a c) :=
    Set.disjoint_left.mpr fun x hx hx' => not_lt.mpr hx'.1 hx
  have h := measureReal_union (μ := gaussianReal 0 v) hd measurableSet_Ico
  rw [Iio_union_Ico_eq_Iio hac] at h
  rw [h, add_sub_cancel_left]
  exact gaussian_window hv hac

variable {d : ℕ}

/-- The completed total at a deterministic time uses only the deletion
history at its event index, including the fresh order of the next event. -/
theorem measurable_totalAt_deletion {M : Model d} (S : RefreshSchedule M) (t : ℝ)
    {g : Point d → ℝ} (hg : Measurable g) (n : ℕ) :
    Measurable[deletionSigma M.toSamplerData n (completed n t)] (totalAt S t g n) := by
  unfold totalAt RefreshSchedule.liveMean
  refine Measurable.add (Finset.measurable_fun_sum _ fun i hi => ?_) ?_
  · exact ((hg.comp (S.measurable_deleted_deletionHistory n i)).const_mul _).mono
      ((deletionSigma_le_completed_succ M.toSamplerData n i).trans
        (((completedFiltration M.toSamplerData n).mono (Finset.mem_range.mp hi)).trans
          (completed_le_deletionSigma M.toSamplerData n _))) le_rfl
  · exact ((Finset.measurable_fun_sum _ fun i _ => hg.comp
      ((measurable_pi_apply i).comp (S.measurable_live_deletionHistory n _))).div_const _).const_mul _

variable (M : Model d) {δ : ℕ → ℝ}

/-- The distribution function of the corrected evidence at the strict stop
converges at every real level. The limiting variance is positive. -/
theorem fine_gaussian_cdf (hδ : ∀ n, 0 < δ n) (hd : Tendsto δ atTop (𝓝 0)) (b : ℝ) :
    Tendsto (fun n => (runLaw M.toSamplerData n).real {ω |
      Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence) < b}) atTop
      (𝓝 ((gaussianReal 0 (lateVariance M).toNNReal).real (Iio b))) := by
  have h := (normalizedRemainder_approx M hδ hd).evidence.1
  have hv : (lateVariance M).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (lateVariance_pos M)).ne'
  have hb : ((gaussianReal 0 (lateVariance M).toNNReal).map id) (frontier (Iio b)) = 0 := by
    rw [Measure.map_id, frontier_Iio]
    have : NullSingletonClass (gaussianReal 0 (lateVariance M).toNNReal) :=
      nullSingletonClass_gaussianReal hv
    exact measure_singleton _
  have ht := ProbabilityMeasure.tendsto_measure_of_null_frontier_of_tendsto' h.tendsto hb
  change Tendsto (fun n => (runLaw M.toSamplerData n).map (fun ω =>
    Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)) (Iio b)) atTop
    (𝓝 (((gaussianReal 0 (lateVariance M).toNNReal).map id) (Iio b))) at ht
  rw [Measure.map_id] at ht
  apply ((ENNReal.tendsto_toReal (measure_ne_top _ _)).comp ht).congr
  intro n
  rw [Function.comp_apply, Measure.map_apply_of_aemeasurable
    (h.forall_aemeasurable n) measurableSet_Iio]
  rfl

/-- Every half-line event of the corrected evidence is approximated by an
event in the deletion history at a fixed integer time. The time depends on
the level and the accuracy. -/
theorem fine_evidence_prefix (M : Model d) {δ : ℕ → ℝ} (hδ : ∀ n, 0 < δ n)
    (hd : Tendsto δ atTop (𝓝 0)) (b : ℝ) {η : ℝ} (he : 0 < η) :
    ∃ (J : ℕ) (E : ∀ n, Set (Noise M.toSamplerData n)),
      (∀ n, MeasurableSet[deletionSigma M.toSamplerData n (completed n J)] (E n)) ∧
      ∀ᶠ n in atTop, (runLaw M.toSamplerData n).real ((E n) ∆ {ω |
        Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence) < b}) ≤ η := by
  let D := M.toSamplerData
  let S := RefreshSchedule.gaussian M
  let G := M.likelihood
  let X (n : ℕ) (ω : Noise D n) : ℝ :=
    Real.sqrt (population n) * (normalizedRemainder M δ n ω - M.evidence)
  have hg : Measurable G := D.likelihood_measurable
  have hX n : Measurable (X n) := ((measurable_normalizedRemainder M δ n).sub_const _).const_mul _
  have h := normalizedRemainder_approx M hδ hd
  have hv : (lateVariance M).toNNReal ≠ 0 := (Real.toNNReal_pos.mpr (lateVariance_pos M)).ne'
  let C := (Real.sqrt (2 * Real.pi * (lateVariance M).toNNReal))⁻¹
  have hC : 0 ≤ C := inv_nonneg.mpr (Real.sqrt_nonneg _)
  let θ := η / (6 * (C + 1))
  have hθ : 0 < θ := div_pos he (by positivity)
  have hCθ : C * (2 * θ) ≤ η / 3 := by
    have h1 : (C + 1) * θ = η / 6 := by
      unfold θ
      field_simp
    have h2 : C * (2 * θ) = 2 * ((C + 1) * θ) - 2 * θ := by ring
    rw [h2, h1]
    linarith only [hθ]
  let s := min 1 (η / 3)
  have hs : 0 < s := lt_min one_pos (by positivity)
  have hs1 : s ≤ 1 := min_le_left _ _
  have hs3 : s ≤ η / 3 := min_le_right _ _
  obtain ⟨J, hJ⟩ := (h.2.2 (θ * s) (mul_pos hθ hs)).exists
  let Zt (n : ℕ) (ω : Noise D n) : ℝ :=
    Real.sqrt (population n) * (totalAt S J G n ω - M.evidence)
  have hZ n : Measurable[deletionSigma D n (completed n J)] (Zt n) :=
    ((measurable_totalAt_deletion S J hg n).sub_const _).const_mul _
  refine ⟨J, fun n => {ω | Zt n ω < b}, fun n => hZ n measurableSet_Iio, ?_⟩
  have hgap := gaussian_increment hv (show b - θ ≤ b + θ by linarith only [hθ])
  have hlim := (fine_gaussian_cdf M hδ hd (b + θ)).sub (fine_gaussian_cdf M hδ hd (b - θ))
  have hlt : (gaussianReal 0 (lateVariance M).toNNReal).real (Iio (b + θ)) -
      (gaussianReal 0 (lateVariance M).toNNReal).real (Iio (b - θ)) < 2 * η / 3 := by
    have h2 : C * (b + θ - (b - θ)) = C * (2 * θ) := by ring
    change _ ≤ C * (b + θ - (b - θ)) at hgap
    rw [h2] at hgap
    linarith only [hgap, hCθ, he]
  filter_upwards [hJ, hlim.eventually_lt_const hlt] with n hn hwin
  let μ := runLaw D n
  let Y (ω : Noise D n) : ℝ :=
    Real.sqrt (population n) * (normalizedRemainder M δ n ω - totalAt S J G n ω)
  let W : Set (Noise D n) := {ω | b - θ ≤ X n ω ∧ X n ω < b + θ}
  have hY (ω : Noise D n) : Y ω = X n ω - Zt n ω := by
    simp only [Y, X, Zt]
    ring
  -- Markov's inequality for the late approximation.
  have htot : MemLp (totalAt S J G n) 2 μ :=
    MemLp.of_bound (measurable_totalAt S J hg n).aestronglyMeasurable 1
      (ae_of_all _ fun ω => abs_gridTotal S (PositivePayoff.likelihood M).bounded n ω _)
  have hcap : L2Cap μ (fun ω => |Y ω|) (θ * s) :=
    L2Cap.of_norm (((h.2.1 n).sub htot).const_mul (Real.sqrt (population n))) hn
  have hmarkov : μ.real {ω | θ ≤ |Y ω|} ≤ η / 3 := by
    have hsq := hcap.square_tail hθ.le
    have hle : θ ^ 2 * μ.real {ω | θ ≤ |Y ω|} ≤ θ ^ 2 * s := by
      refine hsq.trans ?_
      rw [mul_pow]
      exact mul_le_mul_of_nonneg_left
        (by nlinarith only [hs, hs1]) (sq_nonneg θ)
    exact (le_of_mul_le_mul_left hle (pow_pos hθ 2)).trans hs3
  -- The window around the level has small probability.
  have hW : MeasurableSet W :=
    (measurableSet_le measurable_const (hX n)).inter (measurableSet_lt (hX n) measurable_const)
  have hu : {ω | X n ω < b - θ} ∪ W = {ω | X n ω < b + θ} := by
    ext ω
    constructor
    · rintro (hω | hω)
      · exact (show X n ω < b - θ from hω).trans (by linarith only [hθ])
      · exact hω.2
    · intro hω
      by_cases h' : X n ω < b - θ
      · exact Or.inl h'
      · exact Or.inr ⟨not_lt.mp h', hω⟩
  have hdisj : Disjoint {ω | X n ω < b - θ} W :=
    Set.disjoint_left.mpr fun ω hω hω' => not_lt.mpr hω'.1 hω
  have hadd := measureReal_union (μ := μ) hdisj hW
  rw [hu] at hadd
  have hwindow : μ.real W < 2 * η / 3 := by
    change μ.real {ω | X n ω < b + θ} - μ.real {ω | X n ω < b - θ} < 2 * η / 3 at hwin
    linarith only [hwin, hadd]
  have hsub : ({ω | Zt n ω < b} ∆ {ω | X n ω < b}) ⊆ {ω | θ ≤ |Y ω|} ∪ W := by
    intro ω hω
    by_cases hθY : θ ≤ |Y ω|
    · exact Or.inl hθY
    have hlt' := abs_lt.mp (not_le.mp hθY)
    rw [hY ω] at hlt'
    rcases (Set.mem_symmDiff).mp hω with ⟨hz, hx⟩ | ⟨hx, hz⟩
    · have hz' : Zt n ω < b := hz
      have hx' : b ≤ X n ω := not_lt.mp hx
      exact Or.inr ⟨by linarith only [hx', hθ], by linarith only [hz', hlt'.2]⟩
    · have hx' : X n ω < b := hx
      have hz' : b ≤ Zt n ω := not_lt.mp hz
      exact Or.inr ⟨by linarith only [hz', hlt'.1], by linarith only [hx', hθ]⟩
  calc μ.real ({ω | Zt n ω < b} ∆ {ω | X n ω < b})
      ≤ μ.real ({ω | θ ≤ |Y ω|} ∪ W) := measureReal_mono hsub
    _ ≤ μ.real {ω | θ ≤ |Y ω|} + μ.real W := measureReal_union_le _ _
    _ ≤ η := by linarith only [hmarkov, hwindow]

end ParticleReview.Shrinking
